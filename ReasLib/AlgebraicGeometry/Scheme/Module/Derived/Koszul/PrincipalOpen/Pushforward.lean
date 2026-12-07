module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Koszul.PrincipalOpen.UnitCone
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen.Factorization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.Algebra.Homology.DerivedCategory.Koszul.Family

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import ReasLib.RingTheory.Sequence.Koszul.Homotopy.Family
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open KoszulComplex.PowerTower
open PrincipalOpenCech

/-- Every actual stage of the powered affine Koszul tower is perfect. In particular,
stage zero is the Koszul complex on `f`, rather than an unspecified perfect replacement. -/
theorem affineKoszul_isPerfect
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (e : ℕ) :
    RingedSpace.ModuleDerived.IsPerfect
      ((affineDerivedTilde A).obj (derivedStage f e)) := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : F.obj.Additive := ExactFunctor.additive F
  letI : CategoryTheory.Limits.PreservesFiniteLimits F.obj := F.property.1
  letI : CategoryTheory.Limits.PreservesFiniteColimits F.obj := F.property.2
  have h := (tilde.isPerfect_iff (CommRingCat.of A) (cochainStage f e)).mpr
    (KoszulComplex.derivedFamily_isPerfect (fun i ↦ f i ^ (e + 1)))
  exact h.of_iso
    (F.obj.mapDerivedCategoryFactors.app (cochainStage f e)).symm

/-- The actual powered Koszul stage has cohomology supported on the complement of
the principal-open union. This also applies to stage zero and to an empty family.
Each powered generator acts null-homotopically; outside the common zero locus one
of these generators becomes invertible on the stalk. -/
theorem affineKoszul_isSupportedOn
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (e : ℕ) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((affineDerivedTilde A).obj (derivedStage f e))
      ((openSubset f : Set (Spec (CommRingCat.of A)))ᶜ) := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  let C := cochainStage f e
  rw [RingedSpace.ModuleDerived.isSupportedOn_iff]
  intro q
  let hH := F.homologyIso (derivedStage f e) q ≪≫
    F.obj.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat A) q).app C)
  apply (SheafOfModules.supportedOn.iff_of_iso hH _).mpr
  intro p hp
  change p ∉ (openSubset f : Set (Spec (CommRingCat.of A)))
  intro hU
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hU
  have hpi : f i ^ (e + 1) ∉ p.asIdeal := by
    exact fun h ↦ hi (p.isPrime.mem_of_pow_mem (e + 1) h)
  have hann : f i ^ (e + 1) ∈ Module.annihilator A (C.homology q) := by
    let K := KoszulComplex.powerComplex f e
    let j := ComplexShape.embeddingDownNat
    have hm : HomologicalComplex.extendMap ((f i ^ (e + 1)) • 𝟙 K) j =
        (f i ^ (e + 1)) • 𝟙 (K.extend j) := by
      ext k : 1
      by_cases hk : ∃ n, j.f n = k
      · obtain ⟨n, rfl⟩ := hk
        simp [HomologicalComplex.extendMap_f _ j rfl]
      · exact (K.isZero_extend_X j k (fun n hn ↦ hk ⟨n, hn⟩)).eq_of_src _ _
    have hh := (KoszulComplex.Family.scalarHomotopyZero
      (fun k ↦ f k ^ (e + 1)) i).extend j
    rw [hm] at hh
    have hzero : HomologicalComplex.extendMap (0 : K ⟶ K) j = 0 :=
      (j.extendFunctor (ModuleCat A)).map_zero _ _
    rw [hzero] at hh
    exact HomologicalComplex.Homology.mem_annihilator_of_nullHomotopy _ q hh
  have hs : Subsingleton ((tilde (R := CommRingCat.of A) (C.homology q)).presheaf.stalk p) :=
    (IsLocalizedModule.subsingleton_iff p.asIdeal.primeCompl
      (StructureSheaf.toStalkₗ (CommRingCat.of A) (C.homology q) p)).mpr
        (fun m ↦ ⟨f i ^ (e + 1), hpi, Module.mem_annihilator.mp hann m⟩)
  exact ((SheafOfModules.mem_support_iff _ p).mp hp)
    (AddCommGrpCat.isZero_iff_subsingleton.mpr hs)

/-- The actual Koszul stage restricts to zero on the union of the principal
opens. No nonemptiness assumption is needed on the union or on the family. -/
theorem affineKoszul_restrict_isZero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (e : ℕ) :
    CategoryTheory.Limits.IsZero
      ((RingedSpace.moduleRestrictionToOpenDerived
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).obj
          ((affineDerivedTilde A).obj (derivedStage f e))) := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U := openSubset f
  let K := (affineDerivedTilde A).obj (derivedStage f e)
  let R := RingedSpace.moduleRestrictionToOpenDerived X U
  have hsupport := (RingedSpace.ModuleDerived.isSupportedOn_iff K _).mp
    (affineKoszul_isSupportedOn f e)
  have hhom (q : ℤ) : CategoryTheory.Limits.IsZero
      ((DerivedCategory.homologyFunctor _ q).obj (R.obj K)) := by
    let M := (DerivedCategory.homologyFunctor X.Modules q).obj K
    have hM : CategoryTheory.Limits.IsZero
        ((RingedSpace.moduleRestrictionToOpen X U).obj M) := by
      apply (RingedSpace.isZero_iff_stalkModuleCat_isZero _).mpr
      intro x
      have hs : CategoryTheory.Limits.IsZero (RingedSpace.stalkModuleCat M x.val) := by
        apply ModuleCat.isZero_iff_subsingleton.mpr
        apply (subsingleton_iff_forall_eq (0 : RingedSpace.stalkModuleCat M x.val)).mpr
        intro m
        by_contra hm
        exact hsupport q ((RingedSpace.mem_moduleSupport_iff M x.val).mpr ⟨m, hm⟩)
          x.property
      exact ((ModuleCat.extendScalars
        ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x).hom).map_isZero hs).of_iso
          (RingedSpace.Hom.pullbackStalkIso (X.ofRestrict U.isOpenEmbedding) M x).symm
    exact hM.of_iso ((RingedSpace.OpenSubspace.Restriction.exact X U).homologyIso K q)
  have hzero : IsIso (0 : R.obj K ⟶ R.obj K) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro q
    rw [Functor.map_zero]
    exact (hhom q).isIso (hhom q) _
  exact (CategoryTheory.Limits.isIsoZero_iff_source_target_isZero _ _).mp hzero |>.1

/-- Every powered Koszul stage is left orthogonal to a derived module whose
principal-open adjunction unit is invertible. This direction does not require
quasi-coherent cohomology of the target. -/
theorem affineKoszulHom_subsingleton_of_openUnit_isIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (hE : IsIso ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
      (openSubset f)).unit.app E)) (e : ℕ) (n : ℤ) :
    Subsingleton (((affineDerivedTilde A).obj (derivedStage f e))⟦n⟧ ⟶ E) := by
  let R := RingedSpace.moduleRestrictionToOpenDerived
    (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)
  let P := RingedSpace.modulePushforwardFromOpenDerived (openSubset f)
  let adj := derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)
  let K := ((affineDerivedTilde A).obj (derivedStage f e))⟦n⟧
  have hR : CategoryTheory.Limits.IsZero (R.obj K) :=
    ((shiftFunctor _ n).map_isZero (affineKoszul_restrict_isZero f e)).of_iso
      ((R.commShiftIso n).app ((affineDerivedTilde A).obj (derivedStage f e)))
  have hs : Subsingleton (K ⟶ P.obj (R.obj E)) :=
    (adj.homEquiv K (R.obj E)).subsingleton_congr.mp ⟨fun a b ↦ hR.eq_of_src a b⟩
  letI := hE
  refine ⟨fun a b ↦ ?_⟩
  apply (cancel_mono (adj.unit.app E)).mp
  exact hs.elim _ _

/-- For an affine scheme and a finite union of principal opens, the derived
restriction-pushforward unit is invertible exactly when all morphisms from integer shifts of
the associated stage-zero Koszul object vanish. -/
theorem openUnit_isIso_iff_koszulHom_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent
      (Spec (CommRingCat.of A))) :
    IsIso
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj) ↔
      ∀ n : ℤ,
        Subsingleton
          (((affineDerivedTilde A).obj (derivedStage f 0))⟦n⟧ ⟶ E.obj) := by
  constructor
  · intro hIso n
    exact affineKoszulHom_subsingleton_of_openUnit_isIso f E.obj hIso 0 n
  · intro h
    let X := (Spec (CommRingCat.of A)).toRingedSpace
    let U := openSubset f
    let R := RingedSpace.moduleRestrictionToOpenDerived X U
    let P := RingedSpace.modulePushforwardFromOpenDerived U
    let adj := derivedAdjunction X U
    let c := adj.unit.app E.obj
    obtain ⟨B, g, k, hT⟩ := distinguished_cocone_triangle c
    obtain ⟨hB, hRB⟩ := principalOpenUnitTriangle_quasicoherent_and_restrict_isZero
      f E B g k hT
    have hBzero : IsZero B := by
      apply isZero_of_restrict_isZero_of_koszulHom_subsingleton f ⟨B, hB⟩ hRB
      intro n
      let K := ((affineDerivedTilde A).obj (derivedStage f 0))⟦n⟧
      have hR : IsZero (R.obj K) :=
        ((shiftFunctor _ n).map_isZero (affineKoszul_restrict_isZero f 0)).of_iso
          ((R.commShiftIso n).app ((affineDerivedTilde A).obj (derivedStage f 0)))
      have hPush : Subsingleton (K ⟶ P.obj (R.obj E.obj)) :=
        (adj.homEquiv K (R.obj E.obj)).subsingleton_congr.mp
          ⟨fun a b ↦ hR.eq_of_src a b⟩
      have hShift : Subsingleton (K⟦(-1 : ℤ)⟧ ⟶ E.obj) := by
        let e := (shiftFunctorAdd' _ n (-1 : ℤ) (n - 1) (by omega)).app
          ((affineDerivedTilde A).obj (derivedStage f 0))
        refine ⟨fun a b ↦ ?_⟩
        exact (cancel_epi e.hom).mp ((h (n - 1)).elim (e.hom ≫ a) (e.hom ≫ b))
      have hTarget : Subsingleton (K ⟶ E.obj⟦(1 : ℤ)⟧) :=
        ((shiftEquiv' _ (-1 : ℤ) 1 (neg_add_cancel 1)).toAdjunction.homEquiv
          K E.obj).subsingleton_congr.mp hShift
      have hzero (q : K ⟶ B) : q = 0 := by
        obtain ⟨q', hq'⟩ := Triangle.coyoneda_exact₃ (Triangle.mk c g k) hT q
          (hTarget.elim (q ≫ k) 0)
        calc
          q = q' ≫ g := hq'
          _ = 0 ≫ g := congrArg (fun t : K ⟶ P.obj (R.obj E.obj) ↦ t ≫ g)
            (hPush.elim q' 0)
          _ = 0 := zero_comp
      exact ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩
    exact (Triangle.isZero₃_iff_isIso₁ (Triangle.mk c g k) hT).mp hBzero

/-- For an affine scheme and a finite union of principal opens, the derived
restriction-pushforward unit is invertible exactly when every derived extension group from the
associated stage-zero Koszul object is subsingleton. -/
theorem openUnit_isIso_iff_koszulExt_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent
      (Spec (CommRingCat.of A))) :
    IsIso
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj) ↔
      ∀ n : ℤ,
        Subsingleton
          (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f 0), E.obj)) := by
  rw [openUnit_isIso_iff_koszulHom_subsingleton]
  let K := (affineDerivedTilde A).obj (derivedStage f 0)
  have reindex (n : ℤ) :
      Subsingleton (K⟦-n⟧ ⟶ E.obj) ↔ Subsingleton (Ext⁽n⁾(K, E.obj)) :=
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv K E.obj).subsingleton_congr
  constructor
  · intro h n
    exact (reindex n).mp (h (-n))
  · intro h n
    simpa only [neg_neg] using (reindex (-n)).mpr (h (-n))

end AlgebraicGeometry.Scheme.DerivedQCoh
