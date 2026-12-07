module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Koszul.PrincipalOpen.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.OpenPushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.BaseChange.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Comparison.Support
public import Mathlib.Topology.Compactness.Bases
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.CategoryTheory.HomCongr

/-!
# Supported Koszul objects for a two-open cover

For `X = U ∪ V`, with `U` quasi-compact and `V` affine, construct the
stage-zero Koszul object on the canonical affine chart of `V`. Its direct
image has closed support and is perfect. The specified extension-by-zero
comparison gives the shifted Hom vanishing equivalence needed in the
Bondal--van den Bergh induction (Stacks, proof of Theorem 09IS).

The finite family is eliminated only inside an existence proof. No global
choice of a family, a Koszul object, or a perfect replacement is made.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open KoszulComplex.PowerTower
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedKoszul

open PrincipalOpenCech

attribute [local instance] RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing

/-- Stage zero, transported by the canonical affine chart, with no replacement. -/
def chartKoszul (Y : Scheme.{u}) [IsAffine Y] {r : ℕ}
    (f : Fin r → Γ(Y, ⊤)) : RingedSpace.ModuleDerived Y.toRingedSpace :=
  (RingedSpace.modulePullbackDerived Y.isoSpec.hom.toShHom).obj
    ((affineDerivedTilde Γ(Y, ⊤)).obj (derivedStage f 0))

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-compact overlap is a finite principal-open union in the canonical chart.
Neither the scheme nor the finite family is required to be nonempty. -/
theorem exists_principalOpen_family {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (U V : X.Opens) [IsAffine V.toScheme] (hU : IsCompact (U : Set X)) :
    ∃ (r : ℕ) (f : Fin r → Γ(V.toScheme, ⊤)),
      openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U) := by
  classical
  have hW : IsCompact (V.ι ⁻¹' (U : Set X)) := by
    apply V.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    have he : Subtype.val '' (V.ι ⁻¹' (U : Set X)) = (U : Set X) ∩ V := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.2⟩
      · rintro ⟨hxU, hxV⟩
        exact ⟨⟨x, hxV⟩, hxU, rfl⟩
    change IsCompact (Subtype.val '' (V.ι ⁻¹' (U : Set X)))
    rw [he]
    exact hU.inter_of_isOpen (show IsAffineOpen V from (inferInstance : IsAffine V.toScheme)).isCompact
      U.isOpen V.isOpen
  let W := V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U)
  have hc : IsCompact (W : Set (Spec (CommRingCat.of Γ(V.toScheme, ⊤)))) :=
    V.toScheme.isoSpec.inv.homeomorph.isCompact_preimage.mpr hW
  obtain ⟨s, hs, he⟩ := eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
    (fun a : Γ(V.toScheme, ⊤) ↦ (PrimeSpectrum.basicOpen a).1)
    PrimeSpectrum.isTopologicalBasis_basic_opens W.1 hc W.isOpen
  letI : Finite s := hs
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  refine ⟨r, fun i ↦ (e.symm i).val, ?_⟩
  apply SetLike.coe_injective
  change (⨆ i, PrimeSpectrum.basicOpen ((e.symm i).val) :
    TopologicalSpace.Opens (PrimeSpectrum Γ(V.toScheme, ⊤))).carrier = W.carrier
  rw [he]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨(e.symm i).val, (e.symm i).property, hi⟩
  · rintro ⟨a, ha, hx⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨e ⟨a, ha⟩, by simpa using hx⟩

/-- The complement of `U`, viewed inside `V`, is closed in the ambient scheme. -/
theorem complement_image_eq {X : Scheme.{u}} (U V : X.Opens)
    (hcover : U ⊔ V = ⊤) :
    Subtype.val '' (Subtype.val ⁻¹' (U : Set X)ᶜ : Set V) = (U : Set X)ᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have hxUV : x ∈ U ⊔ V := by rw [hcover]; trivial
    have hxV : x ∈ V := hxUV.elim (fun h ↦ False.elim (hx h)) id
    exact ⟨⟨x, hxV⟩, hx, rfl⟩

/-- Support of the specified chart Koszul object on the ambient complement of `U`. -/
theorem chartKoszul_supported {X : Scheme.{u}} (U V : X.Opens)
    [IsAffine V.toScheme] {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) :
    RingedSpace.ModuleDerived.IsSupportedOn (chartKoszul V.toScheme f)
      (Subtype.val ⁻¹' (U : Set X)ᶜ) := by
  have h := RingedSpace.ClosedSubset.InverseImage.derivedPullback_supported
    V.toScheme.isoSpec.hom.toShHom _ _ (affineKoszul_isSupportedOn f 0)
  have he : V.toScheme.isoSpec.hom ⁻¹' (openSubset f : Set _)ᶜ =
      (Subtype.val ⁻¹' (U : Set X)ᶜ : Set V) := by
    rw [hf]
    ext x
    change (¬ V.toScheme.isoSpec.inv (V.toScheme.isoSpec.hom x) ∈ V.ι ⁻¹ᵁ U) ↔ _
    simp
  exact he ▸ h

/-- Closed-support direct image of the actual chart Koszul object is perfect. -/
theorem pushforward_isPerfect {X : Scheme.{u}} (U V : X.Opens)
    [IsAffine V.toScheme] (hcover : U ⊔ V = ⊤)
    {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) :
    RingedSpace.ModuleDerived.IsPerfect
      ((RingedSpace.modulePushforwardFromOpenDerived V).obj (chartKoszul V.toScheme f)) := by
  have hp := RingedSpace.modulePullbackDerived_isPerfect
    V.toScheme.isoSpec.hom.toShHom _ (affineKoszul_isPerfect f 0)
  exact hp.pushforwardFromOpen_of_isSupportedOn
    (by rw [complement_image_eq U V hcover]; exact U.isOpen.isClosed_compl)
    (chartKoszul_supported U V f hf)

/-- The comparison used here is the specified `j_! → Rj_*`, not an arbitrary isomorphism. -/
theorem comparison_isIso {X : Scheme.{u}} (U V : X.Opens)
    [IsAffine V.toScheme] (hcover : U ⊔ V = ⊤)
    {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) :
    IsIso ((RingedSpace.OpenSubspace.ExtensionByZero.derivedToPushforward
      X.toRingedSpace V).app (chartKoszul V.toScheme f)) := by
  letI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace V
  apply RingedSpace.OpenSubspace.ExtensionByZero.derivedToPushforward_app_isIso_of_isSupportedOn
    V U.isOpen.isClosed_compl
  · intro x hx
    have hxUV : x ∈ U ⊔ V := by rw [hcover]; trivial
    exact hxUV.elim (fun h ↦ False.elim (hx h)) id
  · exact chartKoszul_supported U V f hf

/-- All integer shifts have the required Hom vanishing equivalence, for every ambient
 derived module target (quasicoherence of the target is unnecessary). -/
theorem hom_subsingleton_iff {X : Scheme.{u}} (U V : X.Opens)
    [IsAffine V.toScheme] (hcover : U ⊔ V = ⊤)
    {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ) :
    Subsingleton (((RingedSpace.modulePushforwardFromOpenDerived V).obj
      (chartKoszul V.toScheme f))⟦n⟧ ⟶ E) ↔
    Subsingleton ((chartKoszul V.toScheme f)⟦n⟧ ⟶
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E) := by
  letI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace V
  let K := chartKoszul V.toScheme f
  let J := RingedSpace.moduleExtensionByZeroFromOpenDerived X.toRingedSpace V
  letI := comparison_isIso U V hcover f hf
  let c := asIso ((RingedSpace.OpenSubspace.ExtensionByZero.derivedToPushforward
    X.toRingedSpace V).app K)
  let e := ((J.commShiftIso n).app K ≪≫ (shiftFunctor _ n).mapIso c).symm
  exact ((e.homCongr (Iso.refl E)).trans
    ((RingedSpace.OpenSubspace.ExtensionByZero.derivedAdjunction
      X.toRingedSpace V).homEquiv (K⟦n⟧) E)).subsingleton_congr

/-- The finite family and the exact supported Koszul direct image, packaged only as
an existence proposition for the subsequent generator induction. -/
theorem exists_supportedKoszul {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (U V : X.Opens) [IsAffine V.toScheme] (hU : IsCompact (U : Set X))
    (hcover : U ⊔ V = ⊤) :
    ∃ (r : ℕ) (f : Fin r → Γ(V.toScheme, ⊤)),
      openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ∧
      ∃ (K : RingedSpace.moduleDerivedOnOpen X.toRingedSpace V)
        (K' : RingedSpace.ModuleDerived X.toRingedSpace),
        K = chartKoszul V.toScheme f ∧
        K' = (RingedSpace.modulePushforwardFromOpenDerived V).obj K ∧
        RingedSpace.ModuleDerived.IsSupportedOn K (Subtype.val ⁻¹' (U : Set X)ᶜ) ∧
        RingedSpace.ModuleDerived.IsPerfect K' ∧
        ∀ (E : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ),
          Subsingleton (K'⟦n⟧ ⟶ E) ↔
            Subsingleton (K⟦n⟧ ⟶
              (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E) := by
  obtain ⟨r, f, hf⟩ := exists_principalOpen_family U V hU
  exact ⟨r, f, hf, chartKoszul V.toScheme f,
    (RingedSpace.modulePushforwardFromOpenDerived V).obj (chartKoszul V.toScheme f),
    rfl, rfl, chartKoszul_supported U V f hf,
    pushforward_isPerfect U V hcover f hf, hom_subsingleton_iff U V hcover f hf⟩

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedKoszul
