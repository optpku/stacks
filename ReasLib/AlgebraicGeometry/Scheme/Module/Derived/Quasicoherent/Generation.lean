module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Compact
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Generation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Small
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability.SmallSet
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.Brown
public import ReasLib.AlgebraicGeometry.Scheme.CompactOpenInduction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Extension.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.SupportedKoszul
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Koszul.PrincipalOpen.Pushforward

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Biproduct
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback.EssentiallySurjective

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- The categorical retract-and-detection step used by the two-open construction.
The unit is the specified adjunction unit; its inverse is only obtained from the
explicit `hdetect` certificate. -/
theorem isWeakGenerator_biprod_of_retract_of_detection
    {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasShift C ℤ] [HasShift D ℤ]
    (F : C ⥤ D) (R : D ⥤ C) [R.PreservesZeroMorphisms] [R.CommShift ℤ]
    (adj : F ⊣ R) (P : D) (Q K : C) [HasBinaryBiproduct Q K]
    (r : Retract P (F.obj Q)) (hP : IsWeakGenerator P)
    (hdetect : ∀ E : C, (∀ n : ℤ, Subsingleton (K ⟶ E⟦n⟧)) →
      IsIso (adj.unit.app E)) : IsWeakGenerator (Q ⊞ K) := by
  classical
  intro E hE
  by_contra h
  have hvan (n : ℤ) (g : Q ⊞ K ⟶ E⟦n⟧) : g = 0 := by
    by_contra hg
    exact h ⟨n, g, hg⟩
  have hQ (n : ℤ) : Subsingleton (Q ⟶ E⟦n⟧) := by
    refine ⟨fun a b ↦ ?_⟩
    have hz (g : Q ⟶ E⟦n⟧) : g = 0 := by
      have hh := congrArg (fun t => biprod.inl ≫ t) (hvan n (biprod.fst ≫ g))
      simpa using hh
    exact (hz a).trans (hz b).symm
  have hK (n : ℤ) : Subsingleton (K ⟶ E⟦n⟧) := by
    refine ⟨fun a b ↦ ?_⟩
    have hz (g : K ⟶ E⟦n⟧) : g = 0 := by
      have hh := congrArg (fun t => biprod.inr ≫ t) (hvan n (biprod.snd ≫ g))
      simpa using hh
    exact (hz a).trans (hz b).symm
  letI hunit : IsIso (adj.unit.app E) := hdetect E hK
  let eunit : E ≅ R.obj (F.obj E) :=
    @asIso C _ E (R.obj (F.obj E)) (adj.unit.app E) hunit
  have hlocal (n : ℤ) : Subsingleton (F.obj Q ⟶ (F.obj E)⟦n⟧) := by
    let e := (shiftFunctor C n).mapIso eunit ≪≫
      ((R.commShiftIso n).app (F.obj E)).symm
    have hs : Subsingleton (Q ⟶ R.obj ((F.obj E)⟦n⟧)) :=
      ((Iso.refl Q).homCongr e).subsingleton_congr.mp (hQ n)
    exact (adj.homEquiv Q ((F.obj E)⟦n⟧)).subsingleton_congr.mpr hs
  have hz : IsZero (F.obj E) := by
    by_contra hn
    obtain ⟨n, g, hg⟩ := hP hn
    have hh := congrArg (fun t => r.i ≫ t) ((hlocal n).elim (r.r ≫ g) 0)
    exact hg (by simpa using hh)
  exact hE ((R.map_isZero hz).of_iso eunit)

/-- The actual two-open candidates in the proof of Stacks 09IS. The retract
extension supplies `Q`; the second summand is exactly the closed-support direct
image of the stage-zero Koszul complex on the canonical affine chart of `V`.
All witnesses are eliminated inside this proposition, without selecting global data. -/
theorem exists_twoOpen_perfect_candidates {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (U V : X.Opens) [IsAffine V.toScheme]
    (hU : IsCompact (U : Set X)) (hcover : U ⊔ V = ⊤)
    (P : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hP : RingedSpace.ModuleDerived.IsPerfect P) :
    ∃ (Q : RingedSpace.ModuleDerived X.toRingedSpace)
      (r : ℕ) (f : Fin r → Γ(V.toScheme, ⊤)),
      RingedSpace.ModuleDerived.IsPerfect Q ∧
      Nonempty (Retract P
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj Q)) ∧
      PrincipalOpenCech.openSubset f =
        V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U) ∧
      RingedSpace.ModuleDerived.IsPerfect
        (Q ⊞ (RingedSpace.modulePushforwardFromOpenDerived V).obj
          (SupportedKoszul.chartKoszul V.toScheme f)) ∧
      ∀ (E : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ),
        Subsingleton (((RingedSpace.modulePushforwardFromOpenDerived V).obj
          (SupportedKoszul.chartKoszul V.toScheme f))⟦n⟧ ⟶ E) ↔
        Subsingleton ((SupportedKoszul.chartKoszul V.toScheme f)⟦n⟧ ⟶
          (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E) := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  obtain ⟨Q, hQ, hr⟩ := exists_retract_extension_of_isPerfect U.ι P hP
  obtain ⟨r, f, hf⟩ := SupportedKoszul.exists_principalOpen_family U V hU
  refine ⟨Q, r, f, hQ, ?_, hf,
    hQ.biprod (SupportedKoszul.pushforward_isPerfect U V hcover f hf),
    SupportedKoszul.hom_subsingleton_iff U V hcover f hf⟩
  exact hr

/-- Orthogonality to the actual supported direct image makes the specified
principal-open unit invertible on the canonical affine chart of `V`.
This is the affine Koszul detection step, before descent of the unit to `X`. -/
theorem supportedKoszul_chart_unit_isIso {X : Scheme.{u}} (U V : X.Opens)
    [IsAffine V.toScheme] (hcover : U ⊔ V = ⊤)
    {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : PrincipalOpenCech.openSubset f =
      V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : Scheme.ModuleDerived.Quasicoherent X)
    (h : ∀ n : ℤ, Subsingleton
      (((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (SupportedKoszul.chartKoszul V.toScheme f))⟦n⟧ ⟶ E.obj)) :
    IsIso ((RingedSpace.OpenSubspace.Pushforward.derivedAdjunction
      (Spec (CommRingCat.of Γ(V.toScheme, ⊤))).toRingedSpace
      (PrincipalOpenCech.openSubset f)).unit.app
        ((pushforwardCohomologyIn V.toScheme.isoSpec.hom).obj
          ⟨(RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj,
            OpenImmersion.restriction_quasicoherent V E⟩).obj) := by
  let EV : Scheme.ModuleDerived.Quasicoherent V.toScheme :=
    ⟨(RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj,
      OpenImmersion.restriction_quasicoherent V E⟩
  let EC := (pushforwardCohomologyIn V.toScheme.isoSpec.hom).obj EV
  apply (openUnit_isIso_iff_koszulHom_subsingleton f EC).mpr
  intro n
  let K := (RingedSpace.ModuleDerived.Koszul.affineDerivedTilde Γ(V.toScheme, ⊤)).obj
    (KoszulComplex.PowerTower.derivedStage f 0)
  let F := RingedSpace.modulePullbackDerived V.toScheme.isoSpec.hom.toShHom
  letI : F.CommShift ℤ :=
    RingedSpace.modulePullbackDerived.commShift V.toScheme.isoSpec.hom.toShHom
  let adj := RingedSpace.moduleDerivedAdjunction V.toScheme.isoSpec.hom.toShHom
  have hs : Subsingleton ((F.obj K)⟦n⟧ ⟶ EV.obj) :=
    (SupportedKoszul.hom_subsingleton_iff U V hcover f hf E.obj n).mp (h n)
  have hs' : Subsingleton (F.obj (K⟦n⟧) ⟶ EV.obj) :=
    (((F.commShiftIso n).app K).homCongr (Iso.refl EV.obj)).subsingleton_congr.mpr hs
  exact (adj.homEquiv (K⟦n⟧) EV.obj).subsingleton_congr.mp hs'

/-- The actual affine generating family, indexed in the scheme universe. Its sole
member is the structure sheaf in degree zero; no generator existence theorem is
used to define it. -/
noncomputable def affineGeneratingFamily (A : CommRingCat.{u}) :
    PUnit.{u + 1} → Scheme.ModuleDerived.Quasicoherent (Spec A) :=
  fun _ ↦ structureSheaf (Spec A)

/-- Every member of the specified affine family is perfect, by the affine tilde
comparison applied to the regular module in degree zero. -/
theorem affineGeneratingFamily_isPerfect (A : CommRingCat.{u}) (i : PUnit.{u + 1}) :
    RingedSpace.ModuleDerived.IsPerfect (affineGeneratingFamily A i).obj := by
  have h := (affineAssociatedComparison_isPerfect_iff A
    (CategoryTheory.ModuleCat.ringSingle A)).mpr CategoryTheory.ring_single_isPerfect
  exact h.of_iso (((Scheme.ModuleDerived.quasicoherentProperty (Spec A)).ι).mapIso
    (affineComparisonStructureSheafIso A))

/-- Compactness of the actual affine family uses the affine criterion, independently
of the outstanding qcqs compact/perfect theorem. -/
theorem affineGeneratingFamily_isCompactObject (A : CommRingCat.{u})
    (i : PUnit.{u + 1}) : IsCompactObject (affineGeneratingFamily A i) :=
  isCompactObject_of_isPerfect_spec A (affineGeneratingFamily_isPerfect A i)

/-- The specified affine family generates, including for the zero ring. -/
theorem affineGeneratingFamily_isGeneratingFamily (A : CommRingCat.{u}) :
    IsGeneratingFamily (affineGeneratingFamily A) :=
  (affineStructureSheaf_isWeakGenerator A).isGeneratingFamily_punit

noncomputable section

namespace GeneratorInduction
set_option backward.isDefEq.respectTransparency false

/-- Transport along a scheme isomorphism using the actual exact pullback functors. -/
def isoPullbackEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    DerivedQCoh Y ≌ DerivedQCoh X := by
  let d := (OpenImmersion.exactPullbackCompIso e.inv e.hom).symm ≪≫
    OpenImmersion.exactPullbackCongr e.inv_hom_id ≪≫ OpenImmersion.exactPullbackIdIso Y
  let c := (OpenImmersion.exactPullbackCompIso e.hom e.inv).symm ≪≫
    OpenImmersion.exactPullbackCongr e.hom_inv_id ≪≫ OpenImmersion.exactPullbackIdIso X
  exact CategoryTheory.Equivalence.mk (OpenImmersion.pullback e.hom) (OpenImmersion.pullback e.inv)
    (NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (d.app E.obj).symm)
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        exact d.inv.naturality f.hom))
    (NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (c.app E.obj))
      (fun f ↦ by
        apply ObjectProperty.hom_ext
        exact c.hom.naturality f.hom))

/-- The affine base case is the structure sheaf transported along the canonical chart. -/
theorem exists_affine (X : Scheme.{u}) [IsAffine X] :
    ∃ P : DerivedQCoh X,
      RingedSpace.ModuleDerived.IsPerfect P.obj ∧ IsWeakGenerator P := by
  let A := CommRingCat.of Γ(X, ⊤)
  let e := isoPullbackEquivalence X.isoSpec
  letI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  letI : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  letI : e.functor.CommShift ℤ := by
    change (OpenImmersion.pullback X.isoSpec.hom).CommShift ℤ
    exact Functor.CommShift.ofComp
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (OpenImmersion.exactPullback X.isoSpec.hom).mapDerivedCategory
        (OpenImmersion.pullbackMapsTo X.isoSpec.hom)) ℤ
  letI : e.inverse.CommShift ℤ := by
    change (OpenImmersion.pullback X.isoSpec.inv).CommShift ℤ
    exact Functor.CommShift.ofComp
      (ObjectProperty.FullSubcategory.restrict.compιIso
        (OpenImmersion.exactPullback X.isoSpec.inv).mapDerivedCategory
        (OpenImmersion.pullbackMapsTo X.isoSpec.inv)) ℤ
  let P := e.functor.obj (structureSheaf (Spec A))
  have hp : RingedSpace.ModuleDerived.IsPerfect P.obj := by
    have ha := affineGeneratingFamily_isPerfect A PUnit.unit
    have h := RingedSpace.modulePullbackDerived_isPerfect X.isoSpec.hom.toShHom _ ha
    exact h.of_iso ((RingedSpace.modulePullbackDerivedExactIso X.isoSpec.hom.toShHom).symm.app _)
  refine ⟨P, hp, ?_⟩
  exact e.isWeakGenerator_obj _ (affineStructureSheaf_isWeakGenerator A)

end GeneratorInduction

namespace GeneratorInduction
open CategoryTheory.Pretriangulated
set_option backward.isDefEq.respectTransparency false

/-- Source-shift Hom tests on the ambient inclusion detect weak generation. -/
theorem isWeakGenerator_iff_ambient_test {X : Scheme.{u}} (P : DerivedQCoh X) :
    IsWeakGenerator P ↔ ∀ E : DerivedQCoh X,
      (∀ n : ℤ, Subsingleton (P.obj⟦n⟧ ⟶ E.obj)) → IsZero E := by
  let ι := inclusion X
  have reindex (E : DerivedQCoh X) :
      (∀ n : ℤ, Subsingleton (P.obj⟦n⟧ ⟶ E.obj)) ↔
        ∀ n : ℤ, Subsingleton (P ⟶ E⟦n⟧) := by
    have e (n : ℤ) : (P.obj⟦-n⟧ ⟶ E.obj) ≃ (P ⟶ E⟦n⟧) :=
      ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv P.obj E.obj).trans
        (((Iso.refl P.obj).homCongr (((ι.commShiftIso n).app E).symm)).trans
          (ModuleDerived.quasicoherentProperty X).fullyFaithfulι.homEquiv.symm)
    constructor
    · intro h n
      exact (e n).subsingleton_congr.mp (h (-n))
    · intro h n
      have := (e (-n)).subsingleton_congr.mpr (h (-n))
      simpa only [neg_neg] using this
  constructor
  · intro hP E h
    by_contra hE
    obtain ⟨n, f, hf⟩ := hP hE
    exact hf (((reindex E).mp h n).elim f 0)
  · intro h E hE
    by_contra! hn
    apply hE
    apply h E
    apply (reindex E).mpr
    intro n
    exact ⟨fun f g ↦ (hn n f).trans (hn n g).symm⟩

/-- Hom vanishing passes to a retract of the source. -/
theorem hom_subsingleton_of_retract {C : Type*} [Category C] {P Q E : C}
    (r : Retract P Q) (h : Subsingleton (Q ⟶ E)) : Subsingleton (P ⟶ E) := by
  refine ⟨fun f g ↦ ?_⟩
  calc
    f = r.i ≫ (r.r ≫ f) := by simp
    _ = r.i ≫ (r.r ≫ g) := congrArg (fun a ↦ r.i ≫ a) (h.elim _ _)
    _ = g := by simp

/-- Vanishing on an open puts every cohomology sheaf on its complement. -/
theorem supported_compl_of_restrict_isZero (X : RingedSpace.{u})
    (U : TopologicalSpace.Opens X.carrier) (E : RingedSpace.ModuleDerived X)
    (hE : IsZero ((RingedSpace.moduleRestrictionToOpenDerived X U).obj E)) :
    RingedSpace.ModuleDerived.IsSupportedOn E (U : Set X)ᶜ := by
  intro q x hx hxU
  let M := (DerivedCategory.homologyFunctor X.Modules q).obj E
  have hz := (DerivedCategory.homologyFunctor _ q).map_isZero hE
  have hM := hz.of_iso ((RingedSpace.OpenSubspace.Restriction.exact X U).homologyIso E q).symm
  have hx' := (RingedSpace.OpenSubspace.Restriction.mem_support_restriction_iff
    U M (⟨x, hxU⟩ : U)).mpr hx
  have hs := (RingedSpace.isZero_iff_stalkModuleCat_isZero _).mp hM (⟨x, hxU⟩ : U)
  obtain ⟨m, hm⟩ := (RingedSpace.mem_moduleSupport_iff
    (X := X.restrict U.isOpenEmbedding) _ (⟨x, hxU⟩ : U)).mp hx'
  exact hm (@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hs) m 0)
end GeneratorInduction

namespace GeneratorInduction
open CategoryTheory.Pretriangulated
open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open PrincipalOpenCech
set_option backward.isDefEq.respectTransparency false

/-- The inverse images along an isomorphism form the specified exact-derived equivalence. -/
def isoPullbackAmbientEquivalence {X Y : Scheme.{u}} (e : X ≅ Y) :
    RingedSpace.ModuleDerived Y.toRingedSpace ≌ RingedSpace.ModuleDerived X.toRingedSpace :=
  CategoryTheory.Equivalence.mk (OpenImmersion.exactPullback e.hom).mapDerivedCategory
    (OpenImmersion.exactPullback e.inv).mapDerivedCategory
    ((OpenImmersion.exactPullbackCompIso e.inv e.hom).symm ≪≫
      OpenImmersion.exactPullbackCongr e.inv_hom_id ≪≫ OpenImmersion.exactPullbackIdIso Y).symm
    ((OpenImmersion.exactPullbackCompIso e.hom e.inv).symm ≪≫
      OpenImmersion.exactPullbackCongr e.hom_inv_id ≪≫ OpenImmersion.exactPullbackIdIso X)

/-- The specified chart Koszul object detects objects supported on the complementary open. -/
theorem chart_isZero_of_supported_hom {Y : Scheme.{u}} [IsAffine Y]
    (W : Y.Opens) {r : ℕ} (f : Fin r → Γ(Y, ⊤))
    (hf : openSubset f = Y.isoSpec.inv ⁻¹ᵁ W)
    (E : DerivedQCoh Y)
    (hE : RingedSpace.ModuleDerived.IsSupportedOn E.obj (W : Set Y)ᶜ)
    (h : ∀ n : ℤ, Subsingleton ((SupportedKoszul.chartKoszul Y f)⟦n⟧ ⟶ E.obj)) :
    IsZero E.obj := by
  let A := CommRingCat.of Γ(Y, ⊤)
  let e := isoPullbackAmbientEquivalence Y.isoSpec
  let F := e.functor
  let G := e.inverse
  letI : F.CommShift ℤ := by
    change (OpenImmersion.exactPullback Y.isoSpec.hom).mapDerivedCategory.CommShift ℤ
    infer_instance
  let K := (affineDerivedTilde Γ(Y, ⊤)).obj (KoszulComplex.PowerTower.derivedStage f 0)
  let E' : DerivedQCoh (Spec A) := (OpenImmersion.pullback Y.isoSpec.inv).obj E
  let c := RingedSpace.modulePullbackDerivedExactIso Y.isoSpec.hom.toShHom
  have hh (n : ℤ) : Subsingleton (K⟦n⟧ ⟶ E'.obj) := by
    let t : F.obj (K⟦n⟧) ≅ (SupportedKoszul.chartKoszul Y f)⟦n⟧ :=
      (F.commShiftIso n).app K ≪≫ (shiftFunctor _ n).mapIso (c.app K)
    exact (((t.homCongr (Iso.refl E.obj)).symm.trans
      (e.toAdjunction.homEquiv (K⟦n⟧) E.obj)).subsingleton_congr).mp (h n)
  have hs : RingedSpace.ModuleDerived.IsSupportedOn E'.obj
      ((openSubset f : Set (Spec A))ᶜ) := by
    have hs := RingedSpace.ClosedSubset.InverseImage.derivedPullback_supported
      Y.isoSpec.inv.toShHom E.obj (W : Set Y)ᶜ hE
    have hc := RingedSpace.modulePullbackDerivedExactIso Y.isoSpec.inv.toShHom
    have hs' := (RingedSpace.ModuleDerived.supportedOn
      (Y.isoSpec.inv ⁻¹' (W : Set Y)ᶜ)).prop_of_iso (hc.app E.obj).symm hs
    change RingedSpace.ModuleDerived.IsSupportedOn E'.obj _ at hs'
    simpa only [hf, Scheme.Hom.coe_preimage, Set.preimage_compl] using hs'
  have hR : IsZero ((RingedSpace.moduleRestrictionToOpenDerived
      (Spec A).toRingedSpace (openSubset f)).obj E'.obj) :=
    hs.restriction_isZero (openSubset f) (fun _ hx hn ↦ hn hx)
  have hη := (openUnit_isIso_iff_koszulHom_subsingleton f E').mpr hh
  letI := hη
  have hz : IsZero E'.obj := IsZero.of_mono
    ((derivedAdjunction (Spec A).toRingedSpace (openSubset f)).unit.app E'.obj)
    ((RingedSpace.modulePushforwardFromOpenDerived (openSubset f)).map_isZero hR)
  exact IsZero.of_full_of_faithful_of_isZero G E.obj hz

/-- All shifts of the supported Koszul direct image detect the canonical open unit.
The cone is used only in this proposition; no cone or inverse is selected as library data. -/
theorem openUnit_isIso_of_supportedKoszul_hom {X : Scheme.{u}}
    (U V : X.Opens) [IsAffine V.toScheme] [QuasiCompact U.ι]
    (hcover : U ⊔ V = ⊤) {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : DerivedQCoh X)
    (h : ∀ n : ℤ, Subsingleton
      (((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (SupportedKoszul.chartKoszul V.toScheme f))⟦n⟧ ⟶ E.obj)) :
    IsIso ((derivedAdjunction X.toRingedSpace U).unit.app E.obj) := by
  let R := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U
  let P := RingedSpace.modulePushforwardFromOpenDerived U
  let adj := derivedAdjunction X.toRingedSpace U
  let K := (RingedSpace.modulePushforwardFromOpenDerived V).obj
    (SupportedKoszul.chartKoszul V.toScheme f)
  obtain ⟨N, b, c, hT⟩ := distinguished_cocone_triangle (adj.unit.app E.obj)
  have hN : ModuleDerived.quasicoherentProperty X N :=
    (ModuleDerived.quasicoherentProperty X).ext_of_isTriangulatedClosed₃ _ hT
      E.property (openPushforwardRestriction_quasicoherent X U E)
  have hNU := unitTriangle_restrict_isZero X.toRingedSpace U E.obj N b c hT
  have hNs := supported_compl_of_restrict_isZero X.toRingedSpace U N hNU
  have hKR : IsZero (R.obj K) := by
    apply RingedSpace.ModuleDerived.pushforward_restrict_isZero_of_isSupportedOn
      V U (SupportedKoszul.chartKoszul V.toScheme f)
      (Subtype.val ⁻¹' (U : Set X)ᶜ)
      (SupportedKoszul.chartKoszul_supported U V f hf)
    rw [SupportedKoszul.complement_image_eq U V hcover]
    exact Set.disjoint_left.mpr (fun _ hx hxU ↦ hx hxU)
  have hKP (n : ℤ) : Subsingleton (K⟦n⟧ ⟶ P.obj (R.obj E.obj)) := by
    have hz : IsZero (R.obj (K⟦n⟧)) :=
      ((shiftFunctor _ n).map_isZero hKR).of_iso ((R.commShiftIso n).app K)
    exact (adj.homEquiv (K⟦n⟧) (R.obj E.obj)).subsingleton_congr.mp
      ⟨fun a b ↦ hz.eq_of_src a b⟩
  have hKN (n : ℤ) : Subsingleton (K⟦n⟧ ⟶ N) := by
    have hshift : Subsingleton ((K⟦n⟧)⟦(-1 : ℤ)⟧ ⟶ E.obj) := by
      let d := (shiftFunctorAdd' _ n (-1 : ℤ) (n - 1) (by omega)).app K
      exact ((d.homCongr (Iso.refl E.obj)).subsingleton_congr).mp (h (n - 1))
    have ht : Subsingleton (K⟦n⟧ ⟶ E.obj⟦(1 : ℤ)⟧) :=
      ((shiftEquiv' _ (-1 : ℤ) 1 (neg_add_cancel 1)).toAdjunction.homEquiv
        (K⟦n⟧) E.obj).subsingleton_congr.mp hshift
    have hz (a : K⟦n⟧ ⟶ N) : a = 0 := by
      obtain ⟨a', ha'⟩ := Triangle.coyoneda_exact₃
        (Triangle.mk (adj.unit.app E.obj) b c) hT a (ht.elim (a ≫ c) 0)
      calc
        a = a' ≫ b := ha'
        _ = 0 ≫ b := congrArg (fun z ↦ z ≫ b) ((hKP n).elim a' 0)
        _ = 0 := zero_comp
    exact ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
  have hNV : IsZero ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj N) := by
    let NV : DerivedQCoh V.toScheme := ⟨_, openRestriction_quasicoherent X V N hN⟩
    apply chart_isZero_of_supported_hom (V.ι ⁻¹ᵁ U) f hf NV
    · exact RingedSpace.OpenSubspace.Restriction.derived_isSupportedOn
        X.toRingedSpace V N (U : Set X)ᶜ hNs
    · intro n
      exact (SupportedKoszul.hom_subsingleton_iff U V hcover f hf N n).mp (hKN n)
  have hNzero : IsZero N := by
    let O : Bool → X.Opens := fun i ↦ if i then U else V
    have hO : TopologicalSpace.IsOpenCover O := by
      apply top_le_iff.mp
      intro x _
      have hx : x ∈ U ⊔ V := by rw [hcover]; trivial
      rcases hx with hx | hx
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, hx⟩
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hx⟩
    exact RingedSpace.ModuleDerived.isZero_of_restrict_isZero O hO N
      (fun i ↦ by cases i <;> assumption)
  exact (Triangle.isZero₃_iff_isIso₁ (Triangle.mk (adj.unit.app E.obj) b c) hT).mp hNzero
end GeneratorInduction

namespace GeneratorInduction
open CategoryTheory.Pretriangulated
set_option backward.isDefEq.respectTransparency false

/-- The two-open induction step, with exactly the extension and supported Koszul summands. -/
theorem exists_two_open {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U V : X.Opens) [IsAffine V.toScheme] (hU : IsCompact (U : Set X))
    (hcover : U ⊔ V = ⊤)
    (hgen : ∃ P : DerivedQCoh U.toScheme,
      RingedSpace.ModuleDerived.IsPerfect P.obj ∧ IsWeakGenerator P) :
    ∃ P : DerivedQCoh X,
      RingedSpace.ModuleDerived.IsPerfect P.obj ∧ IsWeakGenerator P := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp hU
  obtain ⟨P, hP, hPgen⟩ := hgen
  obtain ⟨Q, hQ, ⟨s⟩⟩ := exists_retract_extension_of_isPerfect U.ι P.obj hP
  obtain ⟨r, f, hf, K, K', hK, hK', _, hKperfect, _⟩ :=
    SupportedKoszul.exists_supportedKoszul U V hU hcover
  subst K
  subst K'
  let K' := (RingedSpace.modulePushforwardFromOpenDerived V).obj
    (SupportedKoszul.chartKoszul V.toScheme f)
  have hB := hQ.biprod hKperfect
  let B : DerivedQCoh X := ⟨Q ⊞ K',
    ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hB.isPseudoCoherent⟩
  refine ⟨B, hB, (isWeakGenerator_iff_ambient_test B).mpr ?_⟩
  intro E h
  let R := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U
  let D := RingedSpace.modulePushforwardFromOpenDerived U
  let adj := RingedSpace.OpenSubspace.Pushforward.derivedAdjunction X.toRingedSpace U
  let sQ : Retract Q (Q ⊞ K') := ⟨biprod.inl, biprod.fst, by simp⟩
  let sK : Retract K' (Q ⊞ K') := ⟨biprod.inr, biprod.snd, by simp⟩
  have hQorth (n : ℤ) : Subsingleton (Q⟦n⟧ ⟶ E.obj) :=
    hom_subsingleton_of_retract (sQ.map (shiftFunctor _ n)) (h n)
  have hKorth (n : ℤ) : Subsingleton (K'⟦n⟧ ⟶ E.obj) :=
    hom_subsingleton_of_retract (sK.map (shiftFunctor _ n)) (h n)
  have hunit := openUnit_isIso_of_supportedKoszul_hom U V hcover f hf E hKorth
  have hQE (n : ℤ) : Subsingleton (Q⟦n⟧ ⟶ D.obj (R.obj E.obj)) := by
    obtain ⟨v, _hv, hv'⟩ := hunit.out
    change v ≫ adj.unit.app E.obj = 𝟙 (D.obj (R.obj E.obj)) at hv'
    refine ⟨fun a b ↦ ?_⟩
    calc
      a = (a ≫ v) ≫ adj.unit.app E.obj := by simp [Category.assoc, hv']
      _ = (b ≫ v) ≫ adj.unit.app E.obj :=
        congrArg (fun z ↦ z ≫ adj.unit.app E.obj) ((hQorth n).elim _ _)
      _ = b := by simp [Category.assoc, hv']
  have hUE : IsZero (R.obj E.obj) := by
    let EU := (OpenImmersion.pullback U.ι).obj E
    have hz : IsZero EU := (isWeakGenerator_iff_ambient_test P).mp hPgen EU (by
      intro n
      have hRQ : Subsingleton (R.obj (Q⟦n⟧) ⟶ EU.obj) :=
        (adj.homEquiv (Q⟦n⟧) (R.obj E.obj)).subsingleton_congr.mpr (hQE n)
      have ht : Subsingleton ((R.obj Q)⟦n⟧ ⟶ EU.obj) :=
        (((R.commShiftIso n).app Q).homCongr (Iso.refl EU.obj)).subsingleton_congr.mp hRQ
      exact hom_subsingleton_of_retract (s.map (shiftFunctor _ n)) ht)
    exact (inclusion U.toScheme).map_isZero hz
  letI := hunit
  have hz : IsZero E.obj := IsZero.of_mono (adj.unit.app E.obj) (D.map_isZero hUE)
  exact IsZero.of_full_of_faithful_of_isZero (inclusion X) E hz

end GeneratorInduction

end

set_option backward.isDefEq.respectTransparency false in
/-- Every quasi-compact quasi-separated scheme has a perfect weak generator of its derived
category of modules with quasicoherent cohomology. -/
theorem exists_isPerfect_isWeakGenerator :
    ∀ {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X],
      ∃ P : Scheme.ModuleDerived.Quasicoherent X,
        RingedSpace.ModuleDerived.IsPerfect P.obj ∧ CategoryTheory.IsWeakGenerator P := by
  intro X _ _
  let P : X.Opens → Prop := fun W ↦
    ∀ (Y : Scheme.{u}) (j : Y ⟶ X) [IsOpenImmersion j], j.opensRange = W →
      ∃ P : DerivedQCoh Y,
        RingedSpace.ModuleDerived.IsPerfect P.obj ∧ IsWeakGenerator P
  have h_affine : ∀ W : X.affineOpens, P W := by
    intro W Y j hj hrange
    have htop : IsAffineOpen (⊤ : Y.Opens) := by
      apply j.isAffineOpen_iff_of_isOpenImmersion.mp
      simpa only [Scheme.Hom.image_top_eq_opensRange, hrange] using (show IsAffineOpen W.1 from W.2)
    letI : IsAffine (⊤ : Y.Opens).toScheme := htop
    letI : IsAffine Y := IsAffine.of_isIso Y.topIso.inv
    exact GeneratorInduction.exists_affine Y
  have h_union : ∀ (U : X.Opens), IsCompact (U : Set X) → ∀ V : X.affineOpens,
      P U → P V → P (U ⊓ V) → P (U ⊔ V) := by
    intro U hUc V hU _hV _hI Y j hj hrange
    let U' : Y.Opens := j ⁻¹ᵁ U
    let V' : Y.Opens := j ⁻¹ᵁ (V : X.Opens)
    have hcover : U' ⊔ V' = ⊤ := by
      change j ⁻¹ᵁ (U ⊔ (V : X.Opens)) = ⊤
      rw [← hrange, Scheme.Hom.preimage_opensRange]
    have hUr : (U'.ι ≫ j).opensRange = U := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      change j ''ᵁ (j ⁻¹ᵁ U) = U
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr le_sup_left]
    have hU' : IsCompact (U' : Set Y) := by
      apply j.isEmbedding.isCompact_iff.mpr
      change IsCompact ((j ''ᵁ (j ⁻¹ᵁ U) : X.Opens) : Set X)
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr le_sup_left]
      exact hUc
    have hV' : IsAffineOpen V' := by
      apply j.isAffineOpen_iff_of_isOpenImmersion.mp
      change IsAffineOpen (j ''ᵁ (j ⁻¹ᵁ (V : X.Opens)))
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr le_sup_right]
      exact V.2
    letI : IsAffine V'.toScheme := hV'
    have hY : IsCompact (Set.univ : Set Y) := by
      apply j.isEmbedding.isCompact_iff.mpr
      rw [Set.image_univ]
      change IsCompact (j.opensRange : Set X)
      rw [hrange]
      exact hUc.union V.2.isCompact
    letI : CompactSpace Y := isCompact_univ_iff.mp hY
    letI : QuasiSeparatedSpace Y := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated j
    exact GeneratorInduction.exists_two_open U' V' hU' hcover (hU U'.toScheme (U'.ι ≫ j) hUr)
  have ht := Scheme.compactOpen_induction_principle_top (X := X) P h_affine h_union
  exact ht X (𝟙 X) (Scheme.Hom.opensRange_of_isIso (𝟙 X))

/-- The geometric perfect weak generator gives a compact generating family indexed
in the scheme universe. The witness is used only in this existential proposition;
no global generating object is selected from the geometric existence theorem. -/
theorem exists_small_compact_generatingFamily {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] :
    ∃ (I : Type u) (E : I → Scheme.ModuleDerived.Quasicoherent X),
      (∀ i, RingedSpace.ModuleDerived.IsPerfect (E i).obj) ∧
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E := by
  obtain ⟨P, hperfect, hweak⟩ := exists_isPerfect_isWeakGenerator (X := X)
  exact ⟨PUnit.{u + 1}, fun _ ↦ P, fun _ ↦ hperfect,
    fun _ ↦ isCompactObject_of_isPerfect hperfect, hweak.isGeneratingFamily_punit⟩

/-- Brown representability on the geometric derived category using only `u`-indexed
coproducts. Small values on shifts of perfect objects suffice: the generating family
is perfect, and the shift-composition isomorphism handles the twice-shifted Brown set.
The functor takes values in the ambient Hom universe; smallness in `u` is explicit. -/
theorem brownRepresentability_of_smallValues {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X]
    (H : (Scheme.ModuleDerived.Quasicoherent X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1})
    (hH : H.rightOp.IsHomological)
    [∀ J : Type u, PreservesLimitsOfShape (Discrete J) H]
    (hsmall : ∀ (P : Scheme.ModuleDerived.Quasicoherent X),
      RingedSpace.ModuleDerived.IsPerfect P.obj →
      ∀ n : ℤ, Small.{u} (H.obj (op (P⟦n⟧)))) :
    ∃ K : Scheme.ModuleDerived.Quasicoherent X,
      Nonempty (preadditiveYoneda.obj K ≅ H) := by
  obtain ⟨I, E, hperfect, hcompact, hgen⟩ :=
    exists_small_compact_generatingFamily (X := X)
  exact brownRepresentability_of_compactGeneratingFamily H hH E hperfect hcompact hgen hsmall

/-- A perfect weak generator of the derived category of modules with quasicoherent cohomology
on a quasi-compact quasi-separated scheme classically generates its compact objects. -/
theorem isClassicalGeneratorOfCompacts {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (G : Scheme.ModuleDerived.Quasicoherent X)
    (hG_perfect : RingedSpace.ModuleDerived.IsPerfect G.obj)
    (hG_generator : CategoryTheory.IsWeakGenerator G) :
    CategoryTheory.IsClassicalGeneratorOfCompacts G := by
  letI : LocallySmall.{u} (Scheme.ModuleDerived.Quasicoherent X) :=
    locallySmall_of_faithful (Scheme.ModuleDerived.Quasicoherent.inclusion X)
  have hcompact : IsCompactObject G := isCompactObject_of_isPerfect hG_perfect
  exact (CategoryTheory.isClassicalGeneratorOfCompacts_iff hcompact).mpr
    (CategoryTheory.IsCompactObject.isClassicalTriangulatedGenerator.{u}
      hcompact hG_generator)

end AlgebraicGeometry.Scheme.DerivedQCoh
