module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Koszul.PrincipalOpen.Pushforward

@[expose] public section

open CategoryTheory
open CategoryTheory.Pretriangulated
open DerivedCategory.TStructure
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open KoszulComplex.PowerTower
open PrincipalOpenCech

/-- Every powered affine Koszul object is concentrated in nonpositive degrees,
also when the family of generators is empty. -/
theorem affineKoszul_isLE_zero {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (e : ℕ) :
    ((affineDerivedTilde A).obj (derivedStage f e)).IsLE 0 := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : F.obj.Additive := ExactFunctor.additive F
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hK : (derivedStage f e).IsLE 0 := by
    change (DerivedCategory.Q.obj
      ((KoszulComplex.powerComplex f e).extend ComplexShape.embeddingDownNat)).IsLE 0
    infer_instance
  letI := hK
  exact (F.obj.map_isZero (DerivedCategory.isZero_of_isLE (derivedStage f e) 0 i hi)).of_iso
    (F.homologyIso (derivedStage f e) i)

/-- Orthogonality in a specified set of degrees propagates from the actual
stage-zero Koszul object to every positive-power stage. The set may be either
half-infinite interval used in truncation detection; no shift-stability of the
set, and no nonemptiness of the generator family, is needed. -/
theorem poweredKoszulExt_subsingleton_of_stageZero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (s : Set ℤ)
    (h : ∀ n ∈ s, Subsingleton
      (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f 0), E))) :
    ∀ e : ℕ, ∀ n ∈ s, Subsingleton
      (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f e), E)) := by
  let Q := (ObjectProperty.ofObj (fun n : s ↦ E⟦(n : ℤ)⟧)).leftOrthogonal
  let P := Q.inverseImage (affineDerivedTilde A)
  letI : P.IsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ ↦
    Q.ext_of_isTriangulatedClosed₂ _ ((affineDerivedTilde A).map_distinguished T hT) h₁ h₃)
  have hzero : KoszulComplex.powerComplex f 0 = KoszulComplex.family f := by
    simp only [KoszulComplex.powerComplex, Nat.zero_add, pow_one]
  have hstage : derivedStage f 0 = KoszulComplex.derivedFamily f :=
    congrArg (fun K : ChainComplex (ModuleCat A) ℕ ↦
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingDownNat)) hzero
  have h' (n : s) : Subsingleton
      ((affineDerivedTilde A).obj (KoszulComplex.derivedFamily f) ⟶ E⟦(n : ℤ)⟧) := by
    have hn := h n n.property
    rw [hstage] at hn
    exact hn
  have hf : P (KoszulComplex.derivedFamily f) := by
    intro Y g hY
    obtain ⟨n⟩ := hY
    exact (h' n).elim g 0
  intro e n hn
  have hp := powers_mem_of_mem P f hf (fun _ ↦ e)
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = 0 := hp a ⟨(⟨n, hn⟩ : s)⟩
  have hb : b = 0 := hp b ⟨(⟨n, hn⟩ : s)⟩
  rw [ha, hb]

/-- On an object restricting to zero, vanishing from the stage-zero Koszul
object in a set of degrees kills the same degrees of maps from the affine unit.
The proof uses the actual powered-stage factorization of cohomology classes. -/
theorem affineUnitExt_subsingleton_of_restrict_isZero_of_koszulExt
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (hE : Limits.IsZero
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (openSubset f)).obj E.obj))
    (s : Set ℤ)
    (h : ∀ n ∈ s, Subsingleton
      (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f 0), E.obj))) :
    ∀ n ∈ s, Subsingleton (Ext⁽n⁾(affineUnitDerived A, E.obj)) := by
  let R := RingedSpace.moduleRestrictionToOpenDerived
    (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)
  have hp := poweredKoszulExt_subsingleton_of_stageZero f E.obj s h
  intro n hn
  let En : ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)) :=
    ⟨E.obj⟦n⟧, (ModuleDerived.quasicoherentProperty
      (Spec (CommRingCat.of A))).le_shift n _ E.property⟩
  have hRn : Limits.IsZero (R.obj En.obj) :=
    ((shiftFunctor _ n).map_isZero hE).of_iso ((R.commShiftIso n).app E.obj)
  have hEn : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      Limits.IsZero
        ((RingedSpace.moduleRestrictionToOpen (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).obj
            ((DerivedCategory.homologyFunctor
              (Spec (CommRingCat.of A)).toRingedSpace.Modules i).obj En.obj)) := by
    intro i _ _
    exact ((DerivedCategory.homologyFunctor _ i).map_isZero hRn).of_iso
      ((RingedSpace.OpenSubspace.Restriction.exact
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).homologyIso En.obj i).symm
  refine ⟨fun a b ↦ ?_⟩
  exact (affineUnitHom_eq_zero_of_poweredStageHom_subsingleton f En hEn
    (fun e ↦ hp e n hn) a).trans
      (affineUnitHom_eq_zero_of_poweredStageHom_subsingleton f En hEn
        (fun e ↦ hp e n hn) b).symm

/-- The distinguished cone of the actual open unit shifts Koszul Ext vanishing
by one. The pushed-forward middle vertex is orthogonal to every powered Koszul
stage by the open restriction/pushforward adjunction. -/
theorem principalOpenUnitCone_koszulExt_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (N : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (b : (RingedSpace.modulePushforwardFromOpenDerived (openSubset f)).obj
      ((RingedSpace.moduleRestrictionToOpenDerived
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).obj E) ⟶ N)
    (c : N ⟶ E⟦(1 : ℤ)⟧)
    (hT : Pretriangulated.Triangle.mk
      ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
        (openSubset f)).unit.app E) b c ∈
        distTriang
          (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (e : ℕ) (n : ℤ)
    (h : Subsingleton
      (Ext⁽n + 1⁾((affineDerivedTilde A).obj (derivedStage f e), E))) :
    Subsingleton (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f e), N)) := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U := openSubset f
  let R := RingedSpace.moduleRestrictionToOpenDerived X U
  let P := RingedSpace.modulePushforwardFromOpenDerived U
  let adj := derivedAdjunction X U
  let K := (affineDerivedTilde A).obj (derivedStage f e)
  let S := K⟦-n⟧
  have hR : Limits.IsZero (R.obj S) :=
    ((shiftFunctor _ (-n)).map_isZero (affineKoszul_restrict_isZero f e)).of_iso
      ((R.commShiftIso (-n)).app K)
  have hPush : Subsingleton (S ⟶ P.obj (R.obj E)) :=
    (adj.homEquiv S (R.obj E)).subsingleton_congr.mp
      ⟨fun g h ↦ hR.eq_of_src g h⟩
  have hTarget : Subsingleton (S ⟶ E⟦(1 : ℤ)⟧) := by
    let shiftIso := (shiftFunctorAdd' _ (1 : ℤ) n (n + 1) (by omega)).app E
    have hs : Subsingleton (K ⟶ (E⟦(1 : ℤ)⟧)⟦n⟧) :=
      (Iso.homCongr (Iso.refl K) shiftIso).subsingleton_congr.mp h
    exact ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
      K (E⟦(1 : ℤ)⟧)).subsingleton_congr.mpr hs
  have hzero (q : S ⟶ N) : q = 0 := by
    obtain ⟨q', hq'⟩ := Pretriangulated.Triangle.coyoneda_exact₃ _ hT q
      (hTarget.elim (q ≫ c) 0)
    calc
      q = q' ≫ b := hq'
      _ = 0 ≫ b := congrArg (fun k ↦ k ≫ b) (hPush.elim q' 0)
      _ = 0 := Limits.zero_comp
  have hs : Subsingleton (S ⟶ N) := ⟨fun a b ↦ (hzero a).trans (hzero b).symm⟩
  exact ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv K N).subsingleton_congr.mp hs

/-- A single copy of the regular module detects homology in its own degree.
Only projectivity of the regular module and the actual cycle quotient are used. -/
theorem isZero_homology_of_singleHom_subsingleton
    {A : Type u} [CommRing A] (M : CochainComplex (ModuleCat A) ℤ) (n : ℤ)
    (h : Subsingleton
      ((DerivedCategory.singleFunctor (ModuleCat A) n).obj (ModuleCat.of A A) ⟶
        DerivedCategory.Q.obj M)) :
    Limits.IsZero (M.homology n) := by
  have hz (φ : ModuleCat.of A A ⟶ M.homology n) : φ = 0 := by
    let ψ := Projective.factorThru φ (M.homologyπ n)
    let g := HomologicalComplex.mkHomFromSingle (ψ ≫ M.iCycles n)
      (fun k _ ↦ by simp [Category.assoc])
    have hg : DerivedCategory.Q.map g = 0 := h.elim _ _
    have hH : HomologicalComplex.homologyMap g n = 0 := by
      apply (cancel_epi ((DerivedCategory.homologyFunctorFactors (ModuleCat A) n).hom.app _)).mp
      have hn := (DerivedCategory.homologyFunctorFactors (ModuleCat A) n).hom.naturality g
      change (DerivedCategory.homologyFunctor (ModuleCat A) n).map
          (DerivedCategory.Q.map g) ≫ _ = _ ≫ HomologicalComplex.homologyMap g n at hn
      rw [hg, Functor.map_zero, Limits.zero_comp] at hn
      exact hn.symm.trans (Limits.comp_zero).symm
    have hcy : HomologicalComplex.cyclesMap g n =
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n
          (ModuleCat.of A A)).hom ≫ ψ := by
      apply (cancel_mono (M.iCycles n)).mp
      simp [g, HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc]
    calc
      φ = ψ ≫ M.homologyπ n := (Projective.factorThru_comp _ _).symm
      _ = (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n
          (ModuleCat.of A A)).inv ≫ HomologicalComplex.cyclesMap g n ≫ M.homologyπ n := by
            rw [hcy]; simp
      _ = 0 := by rw [← HomologicalComplex.homologyπ_naturality, hH]; simp
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (subsingleton_iff_forall_eq (0 : M.homology n)).mpr
  intro m
  have hm := congrArg (fun φ : ModuleCat.of A A ⟶ M.homology n ↦ φ.hom 1)
    (hz (ModuleCat.ofHom (LinearMap.toSpanSingleton A (M.homology n) m)))
  change (LinearMap.toSpanSingleton A (M.homology n) m) 1 = 0 at hm
  simpa only [LinearMap.toSpanSingleton_apply_one] using hm

/-- On an affine scheme, vanishing from the actual affine unit in degree `n`
kills the degree-`n` cohomology sheaf. -/
theorem isZero_homology_of_affineUnitExt_subsingleton
    {A : Type u} [CommRing A]
    (E : ModuleDerived.Quasicoherent (Spec (CommRingCat.of A))) (n : ℤ)
    (h : Subsingleton (Ext⁽n⁾(affineUnitDerived A, E.obj))) :
    Limits.IsZero ((DerivedCategory.homologyFunctor
      (Spec (CommRingCat.of A)).Modules n).obj E.obj) := by
  let G := affineDerivedTilde A
  let F := affineAssociatedComparison (CommRingCat.of A)
  let ι := (ModuleDerived.quasicoherentProperty (Spec (CommRingCat.of A))).ι
  let e := affineExplicitEquivalence (CommRingCat.of A)
  letI : F.Faithful := e.faithful_functor
  letI : G.Faithful := Functor.Faithful.of_iso
    (affineAssociatedComparisonInclusionIso (CommRingCat.of A))
  let M := affineModuleComplex (CommRingCat.of A) E
  let eM : G.obj (DerivedCategory.Q.obj M) ≅ E.obj :=
    (G.mapIso (affineModuleComplexIsoSections (CommRingCat.of A) E)) ≪≫
      (affineAssociatedComparisonInclusionIso (CommRingCat.of A)).symm.app _ ≪≫
      ι.mapIso (e.counitIso.app E)
  let e₀ : affineUnitDerived A ≅ G.obj
      ((DerivedCategory.singleFunctor (ModuleCat A) 0).obj (ModuleCat.of A A)) :=
    G.mapIso (DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
        (ModuleCat.of A A) 0 0 rfl))
  let en : G.obj ((DerivedCategory.singleFunctor (ModuleCat A) n).obj (ModuleCat.of A A)) ≅
      (affineUnitDerived A)⟦-n⟧ :=
    G.mapIso (((DerivedCategory.singleFunctors (ModuleCat A)).shiftIso
      (-n) n 0 (by omega)).app (ModuleCat.of A A)).symm ≪≫
      (G.commShiftIso (-n)).app _ ≪≫ (shiftFunctor _ (-n)).mapIso e₀.symm
  have hs : Subsingleton ((affineUnitDerived A)⟦-n⟧ ⟶ E.obj) :=
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
      (affineUnitDerived A) E.obj).subsingleton_congr.mpr h
  have hM : Limits.IsZero (M.homology n) := by
    apply isZero_homology_of_singleHom_subsingleton M n
    refine ⟨fun g k ↦ G.map_injective ?_⟩
    apply (cancel_mono eM.hom).mp
    apply (cancel_epi en.inv).mp
    exact hs.elim _ _
  let T : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : T.obj.Additive := ExactFunctor.additive T
  exact (T.obj.map_isZero hM).of_iso
    ((DerivedCategory.homologyFunctor _ n).mapIso eM.symm ≪≫
      T.homologyIso (DerivedCategory.Q.obj M) n ≪≫
      T.obj.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat A) n).app M))

/-- Vanishing of the Ext groups from the stage-zero affine Koszul object in degrees at
least `a` makes the degree-`a` lower truncation of the principal-open adjunction unit an
isomorphism. -/
theorem truncGEOpenUnit_isIso_of_extSubsingleton {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (a : ℤ)
    (h_ext : ∀ n : ℤ, a ≤ n →
      Subsingleton
        (Ext⁽n⁾(
          (affineDerivedTilde A).obj (derivedStage f 0), E.obj))) :
    IsIso
      ((t.truncGE a).map
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj)) := by
  let c := (derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
    (openSubset f)).unit.app E.obj
  obtain ⟨N, b, k, hT⟩ := distinguished_cocone_triangle c
  obtain ⟨hN, hRN⟩ := principalOpenUnitTriangle_quasicoherent_and_restrict_isZero
    f E N b k hT
  have hExt : ∀ n ∈ ({n : ℤ | a - 1 ≤ n} : Set ℤ),
      Subsingleton (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f 0), N)) := by
    intro n hn
    exact principalOpenUnitCone_koszulExt_subsingleton f E.obj N b k hT 0 n
      (h_ext (n + 1) (by change a - 1 ≤ n at hn; omega))
  have hUnit := affineUnitExt_subsingleton_of_restrict_isZero_of_koszulExt
    f ⟨N, hN⟩ hRN {n : ℤ | a - 1 ≤ n} hExt
  have hBound : N.IsLE (a - 2) := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    exact isZero_homology_of_affineUnitExt_subsingleton ⟨N, hN⟩ n
      (hUnit n (by change a - 1 ≤ n; omega))
  letI := hBound
  exact t.isIso₂_truncGE_map_of_isLE (Triangle.mk c b k).invRotate
    (inv_rot_of_distTriang _ hT) (a - 1) a (by omega)
    (t.isLE_shift N (a - 2) (-1) (a - 1) (by omega))

/-- The actual Koszul cochain representative has no terms below minus the
number of generators, including for an empty family. -/
theorem koszulCochain_isStrictlyGE {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (e : ℕ) : (cochainStage f e).IsStrictlyGE (-(r : ℤ)) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  let K := KoszulComplex.powerComplex f e
  by_cases h : ∃ j, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    apply Limits.IsZero.of_iso _ (K.extendXIso ComplexShape.embeddingDownNat hj)
    have hrj : r < j := by change -(j : ℤ) = i at hj; omega
    have hid : (LinearMap.id : ⋀[A]^j (Fin r → A) →ₗ[A] ⋀[A]^j (Fin r → A)) = 0 := by
      apply exteriorPower.linearMap_ext
      apply (Pi.basisFun A (Fin r)).ext_alternating
      intro v hv
      have hcard := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at hcard
      omega
    letI : Subsingleton (⋀[A]^j (Fin r → A)) := by
      refine ⟨fun x y ↦ ?_⟩
      exact (DFunLike.congr_fun hid x).trans (DFunLike.congr_fun hid y).symm
    change Limits.IsZero (ModuleCat.of A (⋀[A]^j (Fin r → A)))
    exact ModuleCat.isZero_of_subsingleton _
  · exact K.isZero_extend_X ComplexShape.embeddingDownNat i (fun j hj ↦ h ⟨j, hj⟩)

/-- A K-projective complex supported in degrees at least `l` has no maps
to an object with cohomology strictly below `l`. This uses actual chain maps,
not cohomological orthogonality in the opposite direction. -/
theorem kProjectiveHom_subsingleton_of_bounds
    {A : Type u} [CommRing A] (K : CochainComplex (ModuleCat A) ℤ)
    [K.IsKProjective] (l b : ℤ) [K.IsStrictlyGE l]
    (L : DerivedCategory (ModuleCat A)) (hL : L.IsLE b) (hbl : b < l) :
    Subsingleton (DerivedCategory.Q.obj K ⟶ L) := by
  letI := hL
  let M := DerivedCategory.Q.objPreimage L
  have hM : M.IsLE b := by
    apply (DerivedCategory.isLE_Q_obj_iff M b).mp
    exact t.isLE_of_iso (DerivedCategory.Q.objObjPreimageIso L).symm b
  letI := hM
  let N := M.truncLE b
  let eN : DerivedCategory.Q.obj N ≅ L :=
    asIso (DerivedCategory.Q.map (M.ιTruncLE b)) ≪≫ DerivedCategory.Q.objObjPreimageIso L
  have hzero (g : DerivedCategory.Q.obj K ⟶ L) : g = 0 := by
    let q := (DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.app K ≫ g ≫ eN.inv ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat A)).inv.app N
    obtain ⟨q', hq'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
      ((HomotopyCategory.quotient _ _).obj N)).surjective q
    obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective q'
    have hg' : g' = 0 := by
      ext i : 1
      by_cases hi : i < l
      · exact (K.isZero_of_isStrictlyGE l i hi).eq_of_src _ _
      · exact (N.isZero_of_isStrictlyLE b i (by omega)).eq_of_tgt _ _
    have hq : q = 0 := by
      rw [← hq', hg', Functor.map_zero, Functor.map_zero]
      rfl
    apply (cancel_epi ((DerivedCategory.quotientCompQhIso (ModuleCat A)).hom.app K)).mp
    apply (cancel_mono eN.inv).mp
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat A)).inv.app N)).mp
    simpa [q, Category.assoc] using hq
  exact ⟨fun g k ↦ (hzero g).trans (hzero k).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the degree-`a` lower truncation of the principal-open adjunction unit is an
isomorphism, then the Ext groups from the stage-zero affine Koszul object vanish in degrees
at least `a + r`, where `r` is the number of generators. -/
theorem extSubsingleton_succ_of_truncGEOpenUnit_isIso
    {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (a : ℤ)
    (h_iso : IsIso
      ((t.truncGE a).map
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj))) :
    ∀ n : ℤ, a + (r : ℤ) ≤ n →
      Subsingleton
        (Ext⁽n⁾(
          (affineDerivedTilde A).obj (derivedStage f 0), E.obj)) := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let G := affineDerivedTilde A
  let F := affineAssociatedComparison (CommRingCat.of A)
  let ι := (ModuleDerived.quasicoherentProperty (Spec (CommRingCat.of A))).ι
  let e := affineExplicitEquivalence (CommRingCat.of A)
  letI : F.Faithful := e.faithful_functor
  letI : F.Full := e.full_functor
  letI : G.Faithful := Functor.Faithful.of_iso
    (affineAssociatedComparisonInclusionIso (CommRingCat.of A))
  letI : G.Full := Functor.Full.of_iso
    (affineAssociatedComparisonInclusionIso (CommRingCat.of A))
  let M := (affineAssociatedInverse (CommRingCat.of A)).obj E
  let eM : G.obj M ≅ E.obj :=
    (affineAssociatedComparisonInclusionIso (CommRingCat.of A)).symm.app M ≪≫
      ι.mapIso (e.counitIso.app E)
  let K := cochainStage f 0
  letI : ∀ j, Projective ((KoszulComplex.powerComplex f 0).X j) := fun j ↦ by
    change Projective (ModuleCat.of A (⋀[A]^j (Fin r → A)))
    infer_instance
  letI : K.IsKProjective := by
    change CochainComplex.IsKProjective
      ((KoszulComplex.powerComplex f 0).extend ComplexShape.embeddingDownNat)
    infer_instance
  letI : K.IsStrictlyGE (-(r : ℤ)) := koszulCochain_isStrictlyGE f 0
  let R := RingedSpace.moduleRestrictionToOpenDerived X (openSubset f)
  let P := RingedSpace.modulePushforwardFromOpenDerived (openSubset f)
  let adj := derivedAdjunction X (openSubset f)
  let c := adj.unit.app E.obj
  letI := h_iso
  intro n hn
  let S := (DerivedCategory.Q.obj K)⟦-n⟧
  let Sn := K⟦-n⟧
  letI : Sn.IsStrictlyGE (n - (r : ℤ)) :=
    K.isStrictlyGE_shift (-(r : ℤ)) (-n) (n - (r : ℤ)) (by omega)
  have hSmall : Subsingleton (S ⟶ (t.truncLT a).obj M) := by
    have hs := kProjectiveHom_subsingleton_of_bounds Sn (n - (r : ℤ)) (a - 1)
      ((t.truncLT a).obj M) (by infer_instance) (by omega)
    exact (Iso.homCongr ((DerivedCategory.Q.commShiftIso (-n)).app K)
      (Iso.refl _)).subsingleton_congr.mp hs
  have hR : Limits.IsZero (R.obj (G.obj S)) := by
    let es := (R.mapIso ((G.commShiftIso (-n)).app (DerivedCategory.Q.obj K))) ≪≫
      (R.commShiftIso (-n)).app (G.obj (DerivedCategory.Q.obj K))
    exact ((shiftFunctor _ (-n)).map_isZero (affineKoszul_restrict_isZero f 0)).of_iso es
  have hPush : Subsingleton (G.obj S ⟶ P.obj (R.obj E.obj)) :=
    (adj.homEquiv (G.obj S) (R.obj E.obj)).subsingleton_congr.mp
      ⟨fun g k ↦ hR.eq_of_src g k⟩
  have hUpper : (G.obj ((t.truncGE a).obj M)).IsGE a := by
    let T : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
      ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
    letI : T.obj.Additive := ExactFunctor.additive T
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (T.obj.map_isZero (DerivedCategory.isZero_of_isGE
      ((t.truncGE a).obj M) a i hi)).of_iso (T.homologyIso _ i)
  letI := hUpper
  have hzero (q : S ⟶ M) : q = 0 := by
    let g := G.map q ≫ eM.hom
    have hgπ : g ≫ (t.truncGEπ a).app E.obj = 0 := by
      apply (cancel_mono ((t.truncGE a).map c)).mp
      calc
        (g ≫ (t.truncGEπ a).app E.obj) ≫ (t.truncGE a).map c =
            g ≫ c ≫ (t.truncGEπ a).app _ := by
              exact (Category.assoc ..).trans
                (congrArg (fun z ↦ g ≫ z) ((t.truncGEπ a).naturality c).symm)
        _ = 0 := by rw [← Category.assoc, hPush.elim (g ≫ c) 0, Limits.zero_comp]
        _ = 0 ≫ (t.truncGE a).map c := (Limits.zero_comp).symm
    have hqπ : q ≫ (t.truncGEπ a).app M = 0 := by
      apply G.map_injective
      rw [Functor.map_comp, Functor.map_zero]
      have hfac := t.π_descTruncGE (eM.inv ≫ G.map ((t.truncGEπ a).app M)) a
      calc
        G.map q ≫ G.map ((t.truncGEπ a).app M) =
            g ≫ (eM.inv ≫ G.map ((t.truncGEπ a).app M)) := by simp [g]
        _ = g ≫ ((t.truncGEπ a).app E.obj ≫
            t.descTruncGE (eM.inv ≫ G.map ((t.truncGEπ a).app M)) a) := by rw [hfac]
        _ = 0 := by rw [← Category.assoc, hgπ, Limits.zero_comp]
    obtain ⟨q', hq'⟩ := Triangle.coyoneda_exact₂ _ (t.triangleLTGE_distinguished a M) q hqπ
    rw [hq', hSmall.elim q' 0, Limits.zero_comp]
  have hs : Subsingleton (S ⟶ M) := ⟨fun g k ↦ (hzero g).trans (hzero k).symm⟩
  have hsG : Subsingleton (G.obj S ⟶ G.obj M) :=
    (Functor.FullyFaithful.ofFullyFaithful G).homEquiv.subsingleton_congr.mp hs
  have hsE : Subsingleton ((G.obj (DerivedCategory.Q.obj K))⟦-n⟧ ⟶ E.obj) :=
    (Iso.homCongr ((G.commShiftIso (-n)).app (DerivedCategory.Q.obj K)) eM).subsingleton_congr.mp hsG
  exact ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
    (G.obj (DerivedCategory.Q.obj K)) E.obj).subsingleton_congr.mp hsE

/-- Vanishing of the Ext groups from the stage-zero affine Koszul object in degrees at
most `a + 1` makes the degree-`a` upper truncation of the principal-open adjunction unit an
isomorphism. -/
theorem truncLEOpenUnit_isIso_of_extSubsingleton {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (a : ℤ)
    (h_ext : ∀ n : ℤ, n ≤ a + 1 →
      Subsingleton
        (Ext⁽n⁾(
          (affineDerivedTilde A).obj (derivedStage f 0), E.obj))) :
    IsIso
      ((t.truncLE a).map
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj)) := by
  let c := (derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
    (openSubset f)).unit.app E.obj
  obtain ⟨N, b, k, hT⟩ := distinguished_cocone_triangle c
  obtain ⟨hN, hRN⟩ := principalOpenUnitTriangle_quasicoherent_and_restrict_isZero
    f E N b k hT
  have hExt : ∀ n ∈ ({n : ℤ | n ≤ a} : Set ℤ),
      Subsingleton (Ext⁽n⁾((affineDerivedTilde A).obj (derivedStage f 0), N)) := by
    intro n hn
    exact principalOpenUnitCone_koszulExt_subsingleton f E.obj N b k hT 0 n
      (h_ext (n + 1) (by change n ≤ a at hn; omega))
  have hUnit := affineUnitExt_subsingleton_of_restrict_isZero_of_koszulExt
    f ⟨N, hN⟩ hRN {n : ℤ | n ≤ a} hExt
  have hBound : N.IsGE (a + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro n hn
    exact isZero_homology_of_affineUnitExt_subsingleton ⟨N, hN⟩ n
      (hUnit n (by change n ≤ a; omega))
  exact t.isIso₁_truncLE_map_of_isGE (Triangle.mk c b k) hT a (a + 1) rfl hBound

set_option backward.isDefEq.respectTransparency false in
/-- If the degree-`a` upper truncation of the principal-open adjunction unit is an
isomorphism, then the Ext groups from the stage-zero affine Koszul object vanish in degrees
at most `a - 1`. -/
theorem extSubsingleton_pred_of_truncLEOpenUnit_isIso
    {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : AlgebraicGeometry.Scheme.ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (a : ℤ)
    (h_iso : IsIso
      ((t.truncLE a).map
        ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
          (openSubset f)).unit.app E.obj))) :
    ∀ n : ℤ, n ≤ a - 1 →
      Subsingleton
        (Ext⁽n⁾(
          (affineDerivedTilde A).obj (derivedStage f 0), E.obj)) := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U := openSubset f
  let R := RingedSpace.moduleRestrictionToOpenDerived X U
  let P := RingedSpace.modulePushforwardFromOpenDerived U
  let adj := derivedAdjunction X U
  let K := (affineDerivedTilde A).obj (derivedStage f 0)
  let c := adj.unit.app E.obj
  letI := h_iso
  letI : K.IsLE 0 := affineKoszul_isLE_zero f 0
  intro n hn
  let S := K⟦-n⟧
  letI : S.IsLE n := t.isLE_shift K 0 (-n) n (by omega)
  letI : S.IsLE a := t.isLE_of_le S n a (by omega)
  have hR : Limits.IsZero (R.obj S) :=
    ((shiftFunctor _ (-n)).map_isZero (affineKoszul_restrict_isZero f 0)).of_iso
      ((R.commShiftIso (-n)).app K)
  have hPush : Subsingleton (S ⟶ P.obj (R.obj E.obj)) :=
    (adj.homEquiv S (R.obj E.obj)).subsingleton_congr.mp
      ⟨fun g h ↦ hR.eq_of_src g h⟩
  have hzero (g : S ⟶ E.obj) : g = 0 := by
    let g' := t.liftTruncLE g a
    have hg' : g' ≫ (t.truncLE a).map c = 0 := by
      apply t.to_truncLE_obj_ext
      simpa only [Limits.zero_comp] using
        (calc
          (g' ≫ (t.truncLE a).map c) ≫ (t.truncLEι a).app _ =
              g' ≫ ((t.truncLE a).map c ≫ (t.truncLEι a).app _) := Category.assoc ..
          _ = g' ≫ ((t.truncLEι a).app E.obj ≫ c) :=
            congrArg (fun k ↦ g' ≫ k) ((t.truncLEι a).naturality c)
          _ = (g' ≫ (t.truncLEι a).app E.obj) ≫ c := (Category.assoc ..).symm
          _ = g ≫ c := congrArg (fun k ↦ k ≫ c) (t.liftTruncLE_ι g a)
          _ = 0 := hPush.elim _ _)
    have hg : g' = 0 := (cancel_mono ((t.truncLE a).map c)).mp (by simpa using hg')
    calc
      g = g' ≫ (t.truncLEι a).app E.obj := (t.liftTruncLE_ι g a).symm
      _ = 0 := by rw [hg, Limits.zero_comp]
  have hs : Subsingleton (S ⟶ E.obj) :=
    ⟨fun g h ↦ (hzero g).trans (hzero h).symm⟩
  exact ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv K E.obj).subsingleton_congr.mp hs

end AlgebraicGeometry.Scheme.DerivedQCoh
