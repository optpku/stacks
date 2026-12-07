module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.DeRham
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.SmoothLiftStages
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Connection
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Reduction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients AlgebraicGeometry.Scheme.Modules.DeRham
open DividedPowers.PadicBase
open AlgebraicGeometry.Scheme.Modules.DeRham AlgebraicGeometry.Scheme.Modules.DeRham.Reduction
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Complete

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise affine construction preserves the divided powers of ring elements. -/
theorem affineDividedPowers_sectionMap {R : Type u} [CommRing R] {J : Ideal R}
    (δ : DividedPowers J) (V : (Spec (.of R)).affineOpens) :
    δ.IsDPMorphism (DividedPowers.affine δ V)
      (((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom) := by
  let s : R →+* Γ(Spec (.of R), V.1) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
  have hJ : J.map s = (DividedPowers.affineIdeal (I := J)).ideal V := by
    have he : J.comap (Scheme.ΓSpecIso (.of R)).hom.hom =
        J.map (Scheme.ΓSpecIso (.of R)).inv.hom :=
      (Ideal.map_comap_of_equiv
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv).symm
    rw [DividedPowers.affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, he,
      Ideal.map_map]
    rfl
  refine ⟨hJ.le, ?_⟩
  intro n a ha
  apply Subtype.ext
  funext x
  change (DividedPowers.affineDpow δ V n (s a)).1 x = (s (δ.dpow n a)).1 x
  rw [DividedPowers.affineDpow_apply δ V n (s a)
    (hJ ▸ Ideal.mem_map_of_mem s ha) x]
  change DividedPowers.localizationDpow δ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1) n
      (algebraMap R (StructureSheaf.Localizations R x.1) a) =
    algebraMap R (StructureSheaf.Localizations R x.1) (δ.dpow n a)
  exact (DividedPowers.localization_isDPMorphism δ x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1)).dpow_comp a ha

set_option backward.isDefEq.respectTransparency false in
/-- Over an affine base, compatibility with its ring elements implies compatibility
on every affine open of the base. -/
theorem dividedPowers_compatible_of_globalSections {A : Type u} [CommRing A]
    {IA : Ideal A} (γA : DividedPowers IA)
    (I : (Spec (.of A)).IdealSheafData)
    (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
    (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
      (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
        ((Spec (.of A)).presheaf.map
          (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
    (hI : Affine.idealCompatible IA I) (hγ : Affine.dividedPowersCompatible IA γA I γS)
    {T : Scheme.{u}} (g : T ⟶ Spec (.of A)) (J : T.IdealSheafData)
    (δ : ∀ W : T.affineOpens, DividedPowers (J.ideal W))
    (hbase : ∀ W : T.affineOpens, γA.IsDPMorphism (δ W) (Scheme.Hom.sectionsMap g W)) :
    ∀ (V : (Spec (.of A)).affineOpens) (W : T.affineOpens)
      (hVW : W.1 ≤ g ⁻¹ᵁ V.1),
      (γS V).IsDPMorphism (δ W) (g.appLE V.1 W.1 hVW).hom := by
  intro V W hVW
  let topAffine : (Spec (.of A)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let s : A →+* Γ(Spec (.of A), V.1) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
  have hideal : I.ideal V = IA.map s := by
    have hI' : I = Scheme.IdealSheafData.ofIdealTop
        (IA.comap (Scheme.ΓSpecIso (.of A)).hom.hom) := hI
    have he : IA.comap (Scheme.ΓSpecIso (.of A)).hom.hom =
        IA.map (Scheme.ΓSpecIso (.of A)).inv.hom :=
      (Ideal.map_comap_of_equiv
        (Scheme.ΓSpecIso (.of A)).symm.commRingCatIsoToRingEquiv).symm
    rw [hI', Scheme.IdealSheafData.ofIdealTop_ideal, he, Ideal.map_map]
    rfl
  have hs : γA.IsDPMorphism (γS V) s :=
    DividedPowers.IsDPMorphism.comp _
      (crystallineObject_isDPMorphism_restrict _ I γS hc topAffine V le_top) hγ
  apply DividedPowers.IsDPMorphism.of_comp γA _ _ s _ hideal hs
  have hmap : (g.appLE V.1 W.1 hVW).hom.comp s =
      Scheme.Hom.sectionsMap g W := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫
      (Spec (.of A)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op ≫
        g.appLE V.1 W.1 hVW).hom = _
    rw [Scheme.Hom.map_appLE]
  rw [hmap]
  exact hbase W

set_option backward.isDefEq.respectTransparency false in
/-- On affine spectra the section map is the ring map followed by restriction. -/
theorem sectionsMap_specMap {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (W : (Spec (.of S)).affineOpens) :
    Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom q)) W =
      (((Scheme.ΓSpecIso (.of S)).inv ≫
        (Spec (.of S)).presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom).comp q := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec.map (CommRingCat.ofHom q)).appTop ≫ _).hom = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary relative differentials respect divided powers extended from the base:
the graph of the derivation is a PD morphism into the square-zero extension. -/
theorem dividedPowers_dpow_D_of_base {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {IA : Ideal A} {J : Ideal B} (γA : DividedPowers IA)
    (δ : DividedPowers J) (hJ : J = IA.map (algebraMap A B))
    (hδ : γA.IsDPMorphism δ (algebraMap A B))
    (n : ℕ) (x : B) (hx : x ∈ J) (hn : 1 ≤ n) :
    KaehlerDifferential.D A B (δ.dpow n x) =
      δ.dpow (n - 1) x • KaehlerDifferential.D A B x := by
  letI : Module Bᵐᵒᵖ Ω[B⁄A] :=
    Module.compHom Ω[B⁄A] ((RingHom.id B).fromOpposite (fun x y ↦ Commute.all x y))
  letI : IsCentralScalar B Ω[B⁄A] := ⟨fun _ _ ↦ rfl⟩
  let g : B →+* TrivSqZeroExt B Ω[B⁄A] :=
    { toFun := fun b ↦ ⟨b, KaehlerDifferential.D A B b⟩
      map_zero' := by ext <;> simp
      map_one' := by ext <;> simp
      map_add' := by intro b c; ext <;> simp
      map_mul' := by intro b c; ext <;> simp [Derivation.leibniz, add_comm] }
  have hcomp : g.comp (algebraMap A B) =
      (TrivSqZeroExt.inlHom B Ω[B⁄A]).comp (algebraMap A B) := by
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · rfl
    · change KaehlerDifferential.D A B (algebraMap A B a) = 0
      exact Derivation.map_algebraMap _ _
  have hg : δ.IsDPMorphism (DividedPowers.TrivSqZeroExt.dividedPowers Ω[B⁄A] δ) g := by
    apply DividedPowers.IsDPMorphism.of_comp γA δ _ (algebraMap A B) g hJ hδ
    rw [hcomp]
    exact DividedPowers.IsDPMorphism.comp _
      (DividedPowers.TrivSqZeroExt.inl_isDPMorphism Ω[B⁄A] δ) hδ
  have h := hg.dpow_comp x hx (n := n)
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (g x)] at h
  change (DividedPowers.TrivSqZeroExt.dividedPowers Ω[B⁄A] δ).dpow n
      (TrivSqZeroExt.inl x + TrivSqZeroExt.inr (KaehlerDifferential.D A B x)) =
    g (δ.dpow n x) at h
  rw [DividedPowers.TrivSqZeroExt.dividedPowers_apply δ n x hx] at h
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
  simpa [g, DividedPowers.TrivSqZeroExt.dpowPred, hn0] using
    congrArg TrivSqZeroExt.snd h.symm


section ConnectionLinearity
variable {A B Ω M : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
  [AddCommGroup M] [Module B M] {D : Derivation A B Ω}
/-- The connection is linear for scalars from the base, whose derivative is zero. -/
theorem connection_base_smul (conn : Connection D M) (a : A) (m : M) :
    conn.toAddMonoidHom ((algebraMap A B a) • m) =
      (algebraMap A B a) • conn.toAddMonoidHom m := by
  rw [conn.leibniz]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The extended connection differentials retain base scalar linearity. -/
theorem connection_differential_base_smul
    {δ : DifferentialOperator.DeRham.Family A B Ω}
    (conn : Connection D M) (C : ExteriorCalculus D δ) (n : ℕ) (a : A)
    (x : M ⊗[B] exteriorPower.form B Ω n) :
    Connection.differential conn C n ((algebraMap A B a) • x) =
      (algebraMap A B a) • Connection.differential conn C n x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m ω =>
    change Connection.differential conn C n (((algebraMap A B a) • m) ⊗ₜ[B] ω) = _
    simp only [Connection.differential_tmul, Connection.apply, connection_base_smul,
      map_smul, smul_add, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
end ConnectionLinearity

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [IsAdicComplete (Ideal.span {(p : A)}) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [Smooth f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : AlgebraicGeometry.Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : AlgebraicGeometry.Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpI : IsNilpotent (Ideal.Quotient.mk IA (p : A)))
variable (F : CrisModuleSheaf (Spec (.of A)) I γS hc (smoothLift f I) (smoothLift_x₀ f I))
variable [hcrystal : CrisModuleSheaf.IsCrystal F]
variable [hqc : CrisModuleSheaf.IsLocallyQuasiCoherent F]
section StageIndex

variable (e : ℕ)

/-- The actual chart map from the descended PD base of this stage. -/
noncomputable def stageAffineSectionMap (V : (stageLift γA hpI f e).affineOpens) :
    stageRing γA hpI e →+* Γ(stageLift γA hpI f e, V) :=
  Scheme.Hom.sectionsMap (stageToSpec γA hpI f e) V

/-- Smoothness over the quotient base makes this chart map flat. -/
theorem stageAffineSectionMap_flat (V : (stageLift γA hpI f e).affineOpens) :
    (stageAffineSectionMap γA f hpI e V).Flat :=
  affineSectionMap_flat (stageToSpec γA hpI f e) V

/-- The descended divided powers extend along the genuinely flat stage chart map. -/
theorem stageAffineSectionMap_extendsAlong (V : (stageLift γA hpI f e).affineOpens) :
    (stageRing γA hpI e).dividedPowers.extendsAlong
      (stageAffineSectionMap γA f hpI e V) :=
  DividedPowers.extendsAlong_of_flat (stageRing γA hpI e).dividedPowers
    (stageAffineSectionMap γA f hpI e V) (stageAffineSectionMap_flat γA f hpI e V)

include hI in
/-- The chart ideal is the image of the actual descended base PD ideal. -/
theorem stageAffineSectionMap_map_eq_ker_ideal (V : (stageLift γA hpI f e).affineOpens) :
    (stageRing γA hpI e).ideal.map (stageAffineSectionMap γA f hpI e V) =
      (stageInclusion γA hpI f e I hI).ker.ideal V := sorry

/-- First descend the base PD structure, then extend it along the smooth chart. -/
noncomputable def stageDividedPowers (V : (stageLift γA hpI f e).affineOpens) :
    DividedPowers ((stageInclusion γA hpI f e I hI).ker.ideal V) :=
  DividedPowers.dividedPowers_ofIdealEq
    (stageAffineSectionMap_map_eq_ker_ideal γA f I hI hpI e V)
    (DividedPowers.extensionAlong (stageRing γA hpI e).dividedPowers
      (stageAffineSectionMap γA f hpI e V)
      (stageAffineSectionMap_extendsAlong γA f hpI e V)).dividedPowers

/-- The chart's transported divided powers still extend the descended base. -/
theorem stageDividedPowers_spec (V : (stageLift γA hpI f e).affineOpens) :
    (stageRing γA hpI e).dividedPowers.IsDPMorphism
      (stageDividedPowers γA f I hI hpI e V) (stageAffineSectionMap γA f hpI e V) :=
  DividedPowers.isDPMorphism_ofIdealEq _
    (stageAffineSectionMap_map_eq_ker_ideal γA f I hI hpI e V)
    (DividedPowers.extensionAlong_spec _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The affine stage structure map is the quotient followed by its smooth chart map. -/
theorem stageAffineSectionMap_comp_quotient (V : (stageLift γA hpI f e).affineOpens) :
    (stageAffineSectionMap γA f hpI e V).comp (quotient γA hpI e).toRingHom =
      Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) V := by
  rw [stageToY_comp]
  change (CommRingCat.ofHom (quotient γA hpI e).toRingHom ≫
    (Scheme.ΓSpecIso (.of (stageRing γA hpI e))).inv ≫
      (stageToSpec γA hpI f e).appLE ⊤ V.1 le_top).hom = _
  rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  simp only [Scheme.Hom.sectionsMap, Scheme.Hom.comp_appLE, stageBase, Category.assoc]
  rfl

/-- The transported chart structure preserves the original base divided powers. -/
theorem stageDividedPowers_base_spec (V : (stageLift γA hpI f e).affineOpens) :
    γA.IsDPMorphism (stageDividedPowers γA f I hI hpI e V)
      (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) V) := by
  rw [← stageAffineSectionMap_comp_quotient γA f hpI e V]
  exact DividedPowers.IsDPMorphism.comp _
    (stageDividedPowers_spec γA f I hI hpI e V) (quotient γA hpI e).isDPMorphism

/-- The chart ideal is also generated by the original base ideal. -/
theorem stageDividedPowers_base_ideal (V : (stageLift γA hpI f e).affineOpens) :
    IA.map (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) V) =
      (stageInclusion γA hpI f e I hI).ker.ideal V := by
  rw [← stageAffineSectionMap_comp_quotient γA f hpI e V, ← Ideal.map_map]
  exact stageAffineSectionMap_map_eq_ker_ideal γA f I hI hpI e V

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the extended divided powers on basic opens of `Y_e`. -/
theorem stageDividedPowers_compatible (V : (stageLift γA hpI f e).affineOpens)
    (a : Γ(stageLift γA hpI f e, V)) :
    (stageDividedPowers γA f I hI hpI e V).IsDPMorphism
      (stageDividedPowers γA f I hI hpI e ((stageLift γA hpI f e).affineBasicOpen a))
      ((stageLift γA hpI f e).presheaf.map
        (homOfLE ((stageLift γA hpI f e).basicOpen_le a)).op).hom := by
  apply DividedPowers.IsDPMorphism.of_comp (stageRing γA hpI e).dividedPowers
    _ _ (stageAffineSectionMap γA f hpI e V) _
    (stageAffineSectionMap_map_eq_ker_ideal γA f I hI hpI e V).symm
    (stageDividedPowers_spec γA f I hI hpI e V)
  have hmap : ((stageLift γA hpI f e).presheaf.map
      (homOfLE ((stageLift γA hpI f e).basicOpen_le a)).op).hom.comp
        (stageAffineSectionMap γA f hpI e V) =
      stageAffineSectionMap γA f hpI e ((stageLift γA hpI f e).affineBasicOpen a) := by
    change ((Scheme.ΓSpecIso (.of (stageRing γA hpI e))).inv ≫
      (stageToSpec γA hpI f e).appLE ⊤ V.1 le_top ≫ _).hom = _
    rw [Scheme.Hom.appLE_map]
    rfl
  rw [hmap]
  exact stageDividedPowers_spec γA f I hI hpI e _

/-- A nonzero integer annihilating the stage ring makes every PD-ideal element nilpotent. -/
theorem stageChartIdeal_nil (V : (stageLift γA hpI f e).affineOpens) :
    ∀ x ∈ (stageInclusion γA hpI f e I hI).ker.ideal V, IsNilpotent x := by
  intro x hx
  obtain ⟨k, hk⟩ := stagePrimeNilpotent γA hpI e
  have hpk : (p : Γ(stageLift γA hpI f e, V.1)) ^ k = 0 := by
    simpa only [map_pow, map_natCast, map_zero] using
      congrArg (stageAffineSectionMap γA f hpI e V) hk
  have hkill : ∀ {y : Γ(stageLift γA hpI f e, V.1)},
      y ∈ (stageInclusion γA hpI f e I hI).ker.ideal V → (p ^ k) • y = 0 := by
    intro y _
    simp only [nsmul_eq_mul, Nat.cast_pow, hpk, zero_mul]
  exact ⟨p ^ k, DividedPowers.nilpotent_of_mem_dpIdeal
    (pow_ne_zero k (Fact.out : p.Prime).ne_zero) hkill
    (stageDividedPowers γA f I hI hpI e V) hx⟩

/-- The kernel ideal of `X ⟶ Y_e` with the uniquely extended divided powers is a
divided-power thickening. -/
theorem stageIdeal_thickening :
    IsDividedPowerThickening (stageLift γA hpI f e) (stageInclusion γA hpI f e I hI).ker
      (stageDividedPowers γA f I hI hpI e) (stageDividedPowers_compatible γA f I hI hpI e) := by
  let i := stageInclusion γA hpI f e I hI
  have hnil : i.ker ≤ (stageLift γA hpI f e).nilradical := by
    intro V x hx
    exact mem_nilradical.mpr (stageChartIdeal_nil γA f I hI hpI e V x hx)
  have hs : i.ker.support = ⊤ := top_le_iff.mp (by
    simpa only [Scheme.support_nilradical] using
      Scheme.IdealSheafData.support_antitone hnil)
  change IsThickening i.ker.subschemeι
  refine { toIsClosedImmersion := inferInstance, toSurjective := ⟨?_⟩ }
  rw [← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι, hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The closed-fibre inclusion `X ⟶ Y_e` is a thickening. -/
instance stageInclusion_isThickening :
    IsThickening (stageInclusion γA hpI f e I hI) := by
  let i := stageInclusion γA hpI f e I hI
  letI : IsClosedImmersion (i ≫ stageToY γA hpI f e) := by
    change IsClosedImmersion (stageInclusion γA hpI f e I hI ≫ stageToY γA hpI f e)
    rw [stageInclusion_comp]
    dsimp only [smoothLift_inclusion]
    infer_instance
  letI : IsClosedImmersion i :=
    IsClosedImmersion.of_comp_isClosedImmersion i (stageToY γA hpI f e)
  letI : IsThickening i.imageι := stageIdeal_thickening γA f I hI hpI e
  refine { toIsClosedImmersion := inferInstance, toSurjective := ?_ }
  change Surjective i
  rw [← i.toImage_imageι]
  infer_instance

/-- The closed-fibre inclusion of a stage is a closed immersion. -/
instance stageInclusion_isClosedImmersion :
    IsClosedImmersion (stageInclusion γA hpI f e I hI) := by
  exact (stageInclusion_isThickening γA f I hI hpI e).toIsClosedImmersion

/-- The actual `p`-power-stage crystalline object over `Spec A`. Its thickening is
`Y_e`, and the source is the identity on the original closed fibre. -/
noncomputable def stageObject :
    CrystallineObject (Spec (.of A)) I γS hc (smoothLift f I) (smoothLift_x₀ f I) where
  source := Over.mk (𝟙 (smoothLift f I))
  thickening := stageLift γA hpI f e
  thickeningToBase := stageToY γA hpI f e ≫ f
  inclusion := stageInclusion γA hpI f e I hI
  ideal := (stageInclusion γA hpI f e I hI).ker
  gamma := stageDividedPowers γA f I hI hpI e
  thickening_compatible := stageDividedPowers_compatible γA f I hI hpI e
  inclusion_isThickening := stageInclusion_isThickening γA f I hI hpI e
  ideal_eq_ker := rfl
  source_comm := by
    change stageInclusion γA hpI f e I hI ≫ (stageToY γA hpI f e ≫ f) =
      𝟙 _ ≫ smoothLift_x₀ f I ≫ I.subschemeι
    rw [← Category.assoc, stageInclusion_comp γA hpI f e I hI, Category.id_comp]
    exact pullback.condition

set_option backward.isDefEq.respectTransparency false in
include hγ in
/-- The stage object extends the specified base divided-power structure. -/
theorem stageObject_baseCompatible :
    CrystallineBaseCompatible I γS hc (smoothLift_x₀ f I)
      (stageObject γA f I γS hc hI hpI e) := by
  exact dividedPowers_compatible_of_globalSections γA I γS hc hI hγ
    (stageToY γA hpI f e ≫ f) _ _ (stageDividedPowers_base_spec γA f I hI hpI e)


/-- The identity on the closed fibre is open, so the stage object lies in the
small crystalline site. -/
noncomputable def stageSmallObject :
    smallCrystallineSite (Spec (.of A)) I γS hc
      (smoothLift f I) (smoothLift_x₀ f I) where
  obj := ⟨stageObject γA f I γS hc hI hpI e,
    stageObject_baseCompatible γA f I γS hc hI hγ hpI e⟩
  property := by
    change IsOpenImmersion (𝟙 (smoothLift f I))
    infer_instance


/-- The crystalline coefficient module on `Y_e`, obtained by evaluating the
crystal at the actual `p`-power-stage thickening. -/
noncomputable def stageCoefficient : (stageLift γA hpI f e).Modules :=
  F.obj (stageSmallObject γA f I γS hc hI hγ hpI e)

include hqc in
/-- Finite type of the crystal implies coherence of each stage coefficient. -/
theorem stageCoefficient_isCoherent [IsNoetherianRing A]
    (hft : ∀ Aobj, (F.obj Aobj).IsFiniteType) :
    (stageCoefficient γA f I γS hc hI hγ hpI F e).IsCoherent := by
  letI : IsNoetherianRing (stageRing γA hpI e) := by
    change IsNoetherianRing (A ⧸ (Ideal.span {(p : A)} ^ exponent γA hpI e))
    infer_instance
  letI : IsLocallyNoetherian (stageLift γA hpI f e) :=
    LocallyOfFiniteType.isLocallyNoetherian (stageToSpec γA hpI f e)
  exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType
    (stageCoefficient γA f I γS hc hI hγ hpI F e)).mpr ⟨hqc _, hft _⟩

variable (U : (stageLift γA hpI f e).affineOpens)

/-- The algebra on stage affine-chart functions is induced by `Y_e ⟶ Spec A`. -/
noncomputable abbrev stageChartAlgebra : Algebra A Γ(stageLift γA hpI f e, U.1) :=
  (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U).toAlgebra

/-- The quotient closed-fibre chart of an affine open of `Y_e`. -/
noncomputable def stageFibre :
    Spec (.of (Γ(stageLift γA hpI f e, U.1) ⧸ (stageInclusion γA hpI f e I hI).ker.ideal U)) ⟶
      smoothLift f I :=
  (stageInclusion γA hpI f e I hI).ker.subschemeCover.f U ≫
    inv (stageInclusion γA hpI f e I hI).toImage

set_option backward.isDefEq.respectTransparency false in
/-- The canonical quotient-chart map is open in the actual closed fibre. -/
theorem stageFibre_open : IsOpenImmersion (stageFibre γA f I hI hpI e U) := by
  haveI : IsOpenImmersion ((stageInclusion γA hpI f e I hI).ker.subschemeCover.f U) :=
    (stageInclusion γA hpI f e I hI).ker.subschemeCover.map_prop U
  dsimp only [stageFibre]
  infer_instance

/-- The quotient chart of the closed fibre recovers its ambient affine chart. -/
theorem stageFibre_inclusion :
    stageFibre γA f I hI hpI e U ≫ stageInclusion γA hpI f e I hI =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk ((stageInclusion γA hpI f e I hI).ker.ideal U))) ≫
        U.property.fromSpec := by
  let i := stageInclusion γA hpI f e I hI
  have hi : inv i.toImage ≫ i = i.imageι := by
    rw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc, i.toImage_imageι]
  change (i.ker.subschemeCover.f U ≫ inv i.toImage) ≫ i =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal U))) ≫
      U.property.fromSpec
  rw [Category.assoc, hi, i.ker.subschemeCover_map_subschemeι,
    i.ker.glueDataObjι_ι]

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart square of a stage commutes with the base and closed-fibre maps. -/
theorem stageSquare :
    Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk ((stageInclusion γA hpI f e I hI).ker.ideal U))) ≫
      Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U)) =
      stageFibre γA f I hI hpI e U ≫ smoothLift_x₀ f I ≫ I.subschemeι := by
  have hchart : Spec.map (CommRingCat.ofHom
        (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U)) =
      U.property.fromSpec ≫ (stageToY γA hpI f e ≫ f) := by
    simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp, Scheme.Hom.sectionsMap, CommRingCat.ofHom_hom] using
      IsAffineOpen.SpecMap_appLE_fromSpec (stageToY γA hpI f e ≫ f)
        (isAffineOpen_top (Spec (.of A))) U.property le_top
  rw [hchart, ← Category.assoc, ← stageFibre_inclusion, Category.assoc,
    ← Category.assoc (stageInclusion γA hpI f e I hI), stageInclusion_comp]
  change stageFibre γA f I hI hpI e U ≫ (smoothLift_inclusion f I ≫ f) = _
  rw [show smoothLift_inclusion f I ≫ f = smoothLift_x₀ f I ≫ I.subschemeι from
    pullback.condition]

/-- The affine PD ideal of `X` in an open of `Y_e` is nil, using nilpotence of
`p` in `A / I` together with the stable p-power exponent on the stage. -/
theorem stageIdeal_nil :
    ∀ x ∈ (stageInclusion γA hpI f e I hI).ker.ideal U, IsNilpotent x :=
  stageChartIdeal_nil γA f I hI hpI e U

/-- The affine chart of a stage as a crystalline object over the original closed fibre. -/
noncomputable def stageAffineObject :
    CrystallineObject (Spec (.of A)) I γS hc (smoothLift f I) (smoothLift_x₀ f I) :=
  CechCrisCover.affineCrystallineObject I γS hc (smoothLift_x₀ f I)
    ((stageInclusion γA hpI f e I hI).ker.ideal U) (stageDividedPowers γA f I hI hpI e U)
    (stageIdeal_nil γA f I hI hpI e U)
    (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U)))
    (stageFibre γA f I hI hpI e U) (stageSquare γA f I hI hpI e U)

set_option backward.isDefEq.respectTransparency false in
include hγ in
/-- The affine stage chart agrees with the specified base divided-power structure. -/
theorem stageAffineObject_baseCompatible :
    CrystallineBaseCompatible I γS hc (smoothLift_x₀ f I)
      (stageAffineObject γA f I γS hc hI hpI e U) := by
  apply dividedPowers_compatible_of_globalSections γA I γS hc hI hγ
    (stageAffineObject γA f I γS hc hI hpI e U).thickeningToBase
    (stageAffineObject γA f I γS hc hI hpI e U).ideal
    (stageAffineObject γA f I γS hc hI hpI e U).gamma
  intro W
  change γA.IsDPMorphism (DividedPowers.affine (stageDividedPowers γA f I hI hpI e U) W)
    (Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom
      (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U))) W.1)
  rw [sectionsMap_specMap]
  exact DividedPowers.IsDPMorphism.comp _
    (affineDividedPowers_sectionMap _ W) (stageDividedPowers_base_spec γA f I hI hpI e U)



/-- The affine PD de Rham complex of a stage chart. -/
noncomputable def stageComplex :=
  -- Local instance justification (noncanonical choice): the stage structure map fixes this chart's A-algebra action.
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  CrystallinePDSquareZeroGeometry.deRhamComplex A Γ(stageLift γA hpI f e, U.1)
    (stageDividedPowers γA f I hI hpI e U) I γS hc (smoothLift_x₀ f I)
    (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U)))
    (stageFibre γA f I hI hpI e U) (stageSquare γA f I hI hpI e U)
    (stageIdeal_nil γA f I hI hpI e U)
    (stageAffineObject_baseCompatible γA f I γS hc hI hγ hpI e U)
    (stageFibre_open γA f I hI hpI e U)
    (CrystallinePDSquareZeroGeometry.differentialLift_overAffineBase A
      Γ(stageLift γA hpI f e, U.1) (stageDividedPowers γA f I hI hpI e U)) F

/-- The actual affine chart map `Spec Γ(Y_e, U) ⟶ Y_e`. -/
noncomputable def stageChart : Spec (.of Γ(stageLift γA hpI f e, U.1)) ⟶ stageLift γA hpI f e :=
  U.property.isoSpec.inv ≫ U.1.ι

/-- The affine chart as an object of the small crystalline site. -/
noncomputable def stageAffineSmallObject :
    smallCrystallineSite (Spec (.of A)) I γS hc
      (smoothLift f I) (smoothLift_x₀ f I) where
  obj := ⟨stageAffineObject γA f I γS hc hI hpI e U,
    stageAffineObject_baseCompatible γA f I γS hc hI hγ hpI e U⟩
  property := stageFibre_open γA f I hI hpI e U

/-- The affine closed-fibre chart is a morphism over the closed fibre. -/
theorem stageAffineToWhole_over :
    stageFibre γA f I hI hpI e U ≫ (stageObject γA f I γS hc hI hpI e).source.hom = (stageAffineObject γA f I γS hc hI hpI e U).source.hom := by
  exact Category.comp_id _

/-- The affine chart square commutes with the stage inclusion. -/
theorem stageAffineToWhole_source_comm :
    stageFibre γA f I hI hpI e U ≫ (stageObject γA f I γS hc hI hpI e).inclusion = (stageAffineObject γA f I γS hc hI hpI e U).inclusion ≫ stageChart γA f hpI e U :=
  stageFibre_inclusion γA f I hI hpI e U

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart morphism commutes with the base structure morphism. -/
theorem stageAffineToWhole_base_comm :
    stageChart γA f hpI e U ≫ (stageObject γA f I γS hc hI hpI e).thickeningToBase = (stageAffineObject γA f I γS hc hI hpI e U).thickeningToBase := by
  change U.property.fromSpec ≫ (stageToY γA hpI f e ≫ f) =
    Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U))
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp, Scheme.Hom.sectionsMap, CommRingCat.ofHom_hom] using
    (IsAffineOpen.SpecMap_appLE_fromSpec (stageToY γA hpI f e ≫ f)
      (isAffineOpen_top (Spec (.of A))) U.property le_top).symm

/-- The affine chart pulls back the stage ideal into its chart ideal. -/
theorem stageAffineToWhole_ideal_compatible :
    (stageObject γA f I γS hc hI hpI e).ideal.comap (stageChart γA f hpI e U) ≤ (stageAffineObject γA f I γS hc hI hpI e U).ideal := by
  letI : IsClosedImmersion (stageAffineObject γA f I γS hc hI hpI e U).inclusion :=
    (stageAffineObject γA f I γS hc hI hpI e U).inclusion_isThickening.toIsClosedImmersion
  rw [(stageAffineObject γA f I γS hc hI hpI e U).ideal_eq_ker]
  exact crystallineObject_comap_ker_le_of_square
    (stageAffineObject γA f I γS hc hI hpI e U).inclusion
    (stageObject γA f I γS hc hI hpI e).inclusion
    (stageFibre γA f I hI hpI e U) (stageChart γA f hpI e U)
    (stageAffineToWhole_source_comm γA f I γS hc hI hpI e U)

set_option backward.isDefEq.respectTransparency false in
/-- The affine chart morphism preserves the stage divided powers. -/
theorem stageAffineToWhole_dividedPowers_compatible :
    ∀ (V : (stageObject γA f I γS hc hI hpI e).thickening.affineOpens) (W : (stageAffineObject γA f I γS hc hI hpI e U).thickening.affineOpens)
      (hVW : W.1 ≤ (stageChart γA f hpI e U) ⁻¹ᵁ V.1),
    ((stageObject γA f I γS hc hI hpI e).gamma V).IsDPMorphism ((stageAffineObject γA f I γS hc hI hpI e U).gamma W)
      ((stageChart γA f hpI e U).appLE V.1 W.1 hVW).hom := by
  intro V W hVW
  apply DividedPowers.IsDPMorphism.of_comp γA _ _
    (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) V.1) _
    (stageDividedPowers_base_ideal γA f I hI hpI e V).symm
    (stageDividedPowers_base_spec γA f I hI hpI e V)
  have hmap : ((stageChart γA f hpI e U).appLE V.1 W.1 hVW).hom.comp
      (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) V.1) =
      Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom
        (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U))) W.1 := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫
      (stageToY γA hpI f e ≫ f).appLE ⊤ V.1 le_top ≫
        (stageChart γA f hpI e U).appLE V.1 W.1 hVW).hom = _
    rw [Scheme.Hom.appLE_comp_appLE]
    have h := stageAffineToWhole_base_comm γA f I γS hc hI hpI e U
    change stageChart γA f hpI e U ≫ (stageToY γA hpI f e ≫ f) =
      Spec.map (CommRingCat.ofHom
        (Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) U)) at h
    rw [h]
  rw [hmap, sectionsMap_specMap]
  exact DividedPowers.IsDPMorphism.comp _
    (affineDividedPowers_sectionMap _ W) (stageDividedPowers_base_spec γA f I hI hpI e U)

/-- The actual affine representative maps to the whole stage object. -/
noncomputable def stageAffineToWhole :
    stageAffineSmallObject γA f I γS hc hI hγ hpI e U ⟶
      stageSmallObject γA f I γS hc hI hγ hpI e :=
  ObjectProperty.homMk
    { source := Over.homMk (stageFibre γA f I hI hpI e U)
        (stageAffineToWhole_over γA f I γS hc hI hpI e U)
      thickening := stageChart γA f hpI e U
      source_comm := stageAffineToWhole_source_comm γA f I γS hc hI hpI e U
      base_comm := stageAffineToWhole_base_comm γA f I γS hc hI hpI e U
      ideal_compatible := stageAffineToWhole_ideal_compatible γA f I γS hc hI hpI e U
      dividedPowers_compatible := stageAffineToWhole_dividedPowers_compatible γA f I γS hc hI hpI e U }

/-- The crystal comparison on the stage affine chart. -/
noncomputable def stageCoefficientIso :
    (Scheme.Modules.pullback (stageChart γA f hpI e U)).obj
        (stageCoefficient γA f I γS hc hI hγ hpI F e) ≅
      F.obj (stageAffineSmallObject γA f I γS hc hI hγ hpI e U) :=
  @asIso _ _ _ _ (F.comparison (stageAffineToWhole γA f I γS hc hI hγ hpI e U))
    (CrystallineModuleSheaf.ModuleSheaf.IsCrystal.comparison_isIso _)

/-- Affine sections of the stage coefficient identify with the affine crystal
coefficient. -/
noncomputable def stageCoefficientSectionsIso :
    (stageCoefficient γA f I γS hc hI hγ hpI F e).presheaf.obj (op U.1) ≅
      (F.obj (stageAffineSmallObject γA f I γS hc hI hγ hpI e U)).presheaf.obj (op ⊤) :=
  AlgebraicGeometry.Scheme.Modules.Affine.pullbackSectionsIso U
      (stageCoefficient γA f I γS hc hI hγ hpI F e) ≪≫
    ((Scheme.Modules.toPresheaf _).mapIso
      (stageCoefficientIso γA f I γS hc hI hγ hpI F e U)).app (op ⊤)

/-- The genuine affine crystal coefficient of a stage chart. -/
noncomputable def stageCoefficientModule : ModuleCat.{u} Γ(stageLift γA hpI f e, U.1) :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of Γ(stageLift γA hpI f e, U.1))).inv.hom).obj
    ((F.obj (stageAffineSmallObject γA f I γS hc hI hγ hpI e U)).val.obj (op ⊤))

set_option backward.isDefEq.respectTransparency false in
/-- The affine coefficient comparison respects the chart scalar action. -/
theorem stageCoefficientSectionsEquiv_smul :
    let g : Γ(stageCoefficient γA f I γS hc hI hγ hpI F e, U.1) →
        stageCoefficientModule γA f I γS hc hI hγ hpI F e U :=
      (stageCoefficientSectionsIso γA f I γS hc hI hγ hpI F e U).addCommGroupIsoToAddEquiv
    ∀ (a : Γ(stageLift γA hpI f e, U.1))
      (m : Γ(stageCoefficient γA f I γS hc hI hγ hpI F e, U.1)),
      g (a • m) = a • g m := by
  dsimp only
  let M := stageCoefficient γA f I γS hc hI hγ hpI F e
  let c := (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M
  let k := c ≪≫ stageCoefficientIso γA f I γS hc hI hγ hpI F e U
  let eM := (Scheme.Modules.affineOpenSectionsIso M U).symm ≪≫
    (AlgebraicGeometry.moduleSpecΓFunctor (R := Γ(stageLift γA hpI f e, U.1))).mapIso k
  intro a m
  have he (x : Γ(M, U.1)) :
      (stageCoefficientSectionsIso γA f I γS hc hI hγ hpI F e U).hom x = eM.hom x := by
    change (stageCoefficientIso γA f I γS hc hI hγ hpI F e U).hom.app ⊤
        ((Scheme.Modules.Affine.pullbackSectionsIso U M).hom x) =
      (stageCoefficientIso γA f I γS hc hI hγ hpI F e U).hom.app ⊤
        ((c.inv ≫ c.hom).app ⊤
          ((Scheme.Modules.Affine.pullbackSectionsIso U M).hom x))
    rw [c.inv_hom_id]
    rfl
  exact (he (a • m)).trans ((eM.hom.hom.map_smul a m).trans
    (congrArg (fun x : stageCoefficientModule γA f I γS hc hI hγ hpI F e U ↦ a • x)
      (he m).symm))

/-- The canonical coefficient comparison as a linear equivalence. -/
noncomputable def stageCoefficientSectionsEquiv :
    Γ(stageCoefficient γA f I γS hc hI hγ hpI F e, U.1) ≃ₗ[Γ(stageLift γA hpI f e, U.1)]
      stageCoefficientModule γA f I γS hc hI hγ hpI F e U where
  __ := (stageCoefficientSectionsIso γA f I γS hc hI hγ hpI F e U).addCommGroupIsoToAddEquiv
  map_smul' := stageCoefficientSectionsEquiv_smul γA f I γS hc hI hγ hpI F e U

set_option backward.isDefEq.respectTransparency false in
/-- PD relations vanish on a smooth stage chart. -/
theorem stagePDRelations_eq_bot :
    -- Local instance justification (noncanonical choice): the stage structure map fixes this chart algebra.
    letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
    CrystallinePDDeRham.relations A Γ(stageLift γA hpI f e, U.1)
      (stageDividedPowers γA f I hI hpI e U) = ⊥ := by
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  change KaehlerDifferential.DeRham.ambientDividedPowerRelations
    (A := A) (stageDividedPowers γA f I hI hpI e U) = ⊥
  refine le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro ω ⟨n, x, hx, hn, rfl⟩
  change KaehlerDifferential.D A Γ(stageLift γA hpI f e, U.1)
      ((stageDividedPowers γA f I hI hpI e U).dpow n x) -
    (stageDividedPowers γA f I hI hpI e U).dpow (n - 1) x •
      KaehlerDifferential.D A Γ(stageLift γA hpI f e, U.1) x = 0
  exact sub_eq_zero.mpr (dividedPowers_dpow_D_of_base γA (stageDividedPowers γA f I hI hpI e U)
    (stageDividedPowers_base_ideal γA f I hI hpI e U).symm
    (stageDividedPowers_base_spec γA f I hI hpI e U) n x hx hn)

/-- The PD quotient on a stage chart is identified with ordinary Kähler differentials. -/
noncomputable def stagePDToOrdinary :=
  -- Local instance justification (noncanonical choice): the stage structure map fixes this chart algebra.
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  Submodule.quotEquivOfEqBot _ (stagePDRelations_eq_bot γA f I hI hpI e U)

/-- Canonical comparison of PD one-forms with sheaf one-forms on a stage chart. -/
noncomputable def stagePDFormsComparison :=
  -- Local instance justification (noncanonical choice): the stage structure map fixes this chart algebra.
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  (AlgebraicGeometry.Scheme.RelativeDifferentials.Affine.comparison (stageToY γA hpI f e ≫ f) U).comp
    (stagePDToOrdinary γA f I hI hpI e U).toLinearMap

/-- Bijectivity of the stage PD-form comparison. -/
theorem stagePDFormsComparison_bijective :
    Function.Bijective (stagePDFormsComparison γA f I hI hpI e U) := by
  exact (AlgebraicGeometry.Scheme.RelativeDifferentials.Affine.comparison_bijective
    (stageToY γA hpI f e ≫ f) U).comp
      (stagePDToOrdinary γA f I hI hpI e U).bijective

/-- The uniquely specified stage PD-form/sheaf-section equivalence. -/
noncomputable def stagePDFormsEquiv :=
  LinearEquiv.ofBijective (stagePDFormsComparison γA f I hI hpI e U)
    (stagePDFormsComparison_bijective γA f I hI hpI e U)

/-- Algebraic tensors with PD forms compared to sheaf de Rham terms. -/
noncomputable def stageTensorToSections (n : ℕ) :=
  -- Local instance justification (noncanonical choice): this chart uses the A-action of the stage structure map.
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  (AlgebraicGeometry.Scheme.Modules.Affine.tensorMap U
    (stageCoefficient γA f I γS hc hI hγ hpI F e)
    (forms (stageToY γA hpI f e ≫ f) n)).comp
      (TensorProduct.map
        (stageCoefficientSectionsEquiv γA f I γS hc hI hγ hpI F e U).symm.toLinearMap
        ((AlgebraicGeometry.Scheme.Modules.Affine.exteriorMap U
          (oneForms (stageToY γA hpI f e ≫ f)) n).comp
            (exteriorPower.form.map (stagePDFormsEquiv γA f I hI hpI e U).toLinearMap n)))

include hqc in
/-- Affine quasi-coherence makes the tensor/sheafification comparison bijective. -/
theorem stageTensorToSections_bijective (n : ℕ) :
    Function.Bijective (stageTensorToSections γA f I γS hc hI hγ hpI F e U n) := by
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  letI : (stageCoefficient γA f I γS hc hI hγ hpI F e).IsQuasicoherent := hqc _
  letI : (forms (stageToY γA hpI f e ≫ f) n).IsQuasicoherent :=
    SheafOfModules.RingedSite.ExteriorPower.isQuasicoherent
      (oneForms (stageToY γA hpI f e ≫ f)) n
  let E := stagePDFormsEquiv γA f I hI hpI e U
  have hl : Function.LeftInverse (exteriorPower.form.map E.symm.toLinearMap n)
      (exteriorPower.form.map E.toLinearMap n) := by
    intro x
    change ((exteriorPower.form.map E.symm.toLinearMap n).comp
      (exteriorPower.form.map E.toLinearMap n)) x = x
    rw [← exteriorPower.form.map_comp]
    have h : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id :=
      LinearMap.ext fun y ↦ E.symm_apply_apply y
    rw [h, exteriorPower.form.map_id]
    rfl
  have hr : Function.RightInverse (exteriorPower.form.map E.symm.toLinearMap n)
      (exteriorPower.form.map E.toLinearMap n) := by
    intro x
    change ((exteriorPower.form.map E.toLinearMap n).comp
      (exteriorPower.form.map E.symm.toLinearMap n)) x = x
    rw [← exteriorPower.form.map_comp]
    have h : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun y ↦ E.apply_symm_apply y
    rw [h, exteriorPower.form.map_id]
    rfl
  exact (AlgebraicGeometry.Scheme.Modules.Affine.tensorMap_bijective U
    (stageCoefficient γA f I γS hc hI hγ hpI F e)
    (forms (stageToY γA hpI f e ≫ f) n)).comp
      (TensorProduct.map_bijective
        (stageCoefficientSectionsEquiv γA f I γS hc hI hγ hpI F e U).symm.bijective
        ((AlgebraicGeometry.Scheme.Modules.Affine.exteriorMap_bijective U
          (oneForms (stageToY γA hpI f e ≫ f)) n).comp ⟨hl.injective, hr.surjective⟩))

/-- The canonical affine tensor comparison as a linear equivalence. -/
noncomputable def stageTensorSectionsEquiv (n : ℕ) :=
  LinearEquiv.ofBijective (stageTensorToSections γA f I γS hc hI hγ hpI F e U n)
    (stageTensorToSections_bijective γA f I γS hc hI hγ hpI F e U n)

/-- Affine de Rham terms identify with sections of the sheaf terms. -/
noncomputable def stageTermSectionsEquiv (n : ℕ) :
    (stageComplex γA f I γS hc hI hγ hpI F e U).X n ≃+
      Γ(term (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e) n, U.1) :=
  match n with
  | 0 =>
      (TensorProduct.rid Γ(stageLift γA hpI f e, U.1)
          (stageCoefficientModule γA f I γS hc hI hγ hpI F e U)).symm.toAddEquiv.trans
        (stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U 0).toAddEquiv
  | n + 1 => (stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U (n + 1)).toAddEquiv

/-- Local de Rham differentiation on sheaf sections of a stage chart. -/
noncomputable def stageLocalDifferential (n : ℕ) :
    Γ(term (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e) n, U.1) →+
      Γ(term (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e) (n + 1), U.1) :=
  (stageTermSectionsEquiv γA f I γS hc hI hγ hpI F e U (n + 1)).toAddMonoidHom.comp
    (((stageComplex γA f I γS hc hI hγ hpI F e U).d n (n + 1)).hom.comp
      (stageTermSectionsEquiv γA f I γS hc hI hγ hpI F e U n).symm.toAddMonoidHom)

/-- Transporting the affine complex differential preserves its square-zero law. -/
theorem stageLocalDifferential_comp (n : ℕ) :
    (stageLocalDifferential γA f I γS hc hI hγ hpI F e U (n + 1)).comp
      (stageLocalDifferential γA f I γS hc hI hγ hpI F e U n) = 0 := by
  ext m
  have hz := congrArg
    (fun k : (stageComplex γA f I γS hc hI hγ hpI F e U).X n ⟶
        (stageComplex γA f I γS hc hI hγ hpI F e U).X (n + 1 + 1) ↦
      k ((stageTermSectionsEquiv γA f I γS hc hI hγ hpI F e U n).symm m))
    ((stageComplex γA f I γS hc hI hγ hpI F e U).d_comp_d n (n + 1) (n + 1 + 1))
  change ((stageComplex γA f I γS hc hI hγ hpI F e U).d (n + 1) (n + 1 + 1)).hom
    (((stageComplex γA f I γS hc hI hγ hpI F e U).d n (n + 1)).hom
      ((stageTermSectionsEquiv γA f I γS hc hI hγ hpI F e U n).symm m)) = 0 at hz
  simpa [stageLocalDifferential] using
    congrArg (stageTermSectionsEquiv γA f I γS hc hI hγ hpI F e U (n + 1 + 1)) hz

/-- The stage sheaf term with scalars restricted to `A`. -/
noncomputable abbrev stageSheafTerm (n : ℕ) :=
  baseTerm (stageToY γA hpI f e ≫ f) (stageCoefficient γA f I γS hc hI hγ hpI F e) n

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The stage local differential respects the original base-ring scalar action. -/
theorem stageLocalDifferential_smul (n : ℕ) :
    let d : (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj.obj (op U.1) →
        (stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1)).obj.obj (op U.1) :=
      stageLocalDifferential γA f I γS hc hI hγ hpI F e U n
    ∀ (a : A) (m : (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj.obj (op U.1)),
      d (a • m) = a • d m := by
  letI : Algebra A Γ(stageLift γA hpI f e, U.1) := stageChartAlgebra γA f hpI e U
  dsimp only
  intro a m
  have hsmul (k : ℕ)
      (x : (stageSheafTerm γA f I γS hc hI hγ hpI F e k).obj.obj (op U.1)) :
      a • x = @SMul.smul Γ(stageLift γA hpI f e, U.1)
        Γ(term (stageToY γA hpI f e ≫ f)
          (stageCoefficient γA f I γS hc hI hγ hpI F e) k, U.1) inferInstance
        (algebraMap A Γ(stageLift γA hpI f e, U.1) a) x := by
    change @SMul.smul Γ(stageLift γA hpI f e, U.1)
      Γ(term (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e) k, U.1) inferInstance
      (((stageLift γA hpI f e).presheaf.map
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom
          (Scheme.Hom.globalSectionsMap (stageToY γA hpI f e ≫ f) a)) x = _
    rw [Scheme.Hom.globalSectionsMap_eq_appTop]
    rfl
  rw [hsmul n, hsmul (n + 1)]
  cases n with
  | zero =>
    let x : Γ(term (stageToY γA hpI f e ≫ f)
      (stageCoefficient γA f I γS hc hI hγ hpI F e) 0, U.1) := m
    let E0 := (TensorProduct.rid Γ(stageLift γA hpI f e, U.1)
        (stageCoefficientModule γA f I γS hc hI hγ hpI F e U)).symm.trans
      (stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U 0)
    let E1 := stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U 1
    change E1 (((stageComplex γA f I γS hc hI hγ hpI F e U).d 0 1).hom
      (E0.symm ((algebraMap A Γ(stageLift γA hpI f e, U.1) a) • x))) =
      (algebraMap A Γ(stageLift γA hpI f e, U.1) a) •
        E1 (((stageComplex γA f I γS hc hI hγ hpI F e U).d 0 1).hom (E0.symm x))
    rw [E0.symm.map_smul, ← E1.map_smul]
    apply congrArg E1
    simp only [stageComplex, CrystallinePDSquareZeroGeometry.deRhamComplex,
      Connection.deRhamComplex_d_zero]
    exact connection_base_smul
      (M := stageCoefficientModule γA f I γS hc hI hγ hpI F e U) _ a (E0.symm x)
  | succ k =>
    let x : Γ(term (stageToY γA hpI f e ≫ f)
      (stageCoefficient γA f I γS hc hI hγ hpI F e) (k + 1), U.1) := m
    let E0 := stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U (k + 1)
    let E1 := stageTensorSectionsEquiv γA f I γS hc hI hγ hpI F e U (k + 2)
    change E1 (((stageComplex γA f I γS hc hI hγ hpI F e U).d (k + 1) (k + 2)).hom
      (E0.symm ((algebraMap A Γ(stageLift γA hpI f e, U.1) a) • x))) =
      (algebraMap A Γ(stageLift γA hpI f e, U.1) a) •
        E1 (((stageComplex γA f I γS hc hI hγ hpI F e U).d (k + 1) (k + 2)).hom (E0.symm x))
    rw [E0.symm.map_smul, ← E1.map_smul]
    apply congrArg E1
    simp only [stageComplex, CrystallinePDSquareZeroGeometry.deRhamComplex,
      Connection.deRhamComplex_d_succ]
    exact connection_differential_base_smul _ _ (k + 1) a _

/-- The local geometric differential is A-linear. -/
noncomputable def stageLocalLinearDifferential (n : ℕ) :
    (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj.obj (op U.1) ⟶
      (stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1)).obj.obj (op U.1) :=
  let source := (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj.obj (op U.1)
  let target := (stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1)).obj.obj (op U.1)
  @ModuleCat.ofHom A _ source target source.isAddCommGroup source.isModule
    target.isAddCommGroup target.isModule
    { toFun := stageLocalDifferential γA f I γS hc hI hγ hpI F e U n
      map_add' := map_add _
      map_smul' := stageLocalDifferential_smul γA f I γS hc hI hγ hpI F e U n }

/-- The stage affine differentials commute with affine-open restriction. -/
theorem stageBasisDifferential_naturality (n : ℕ)
    {V W : (InducedCategory (stageLift γA hpI f e).Opens
      (fun U : (stageLift γA hpI f e).affineOpens ↦ U.1))ᵒᵖ} (i : V ⟶ W) :
    ((AlgebraicGeometry.Scheme.AffineSheaf.affineInclusion (stageLift γA hpI f e)).op ⋙
      (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj).map i ≫
        stageLocalLinearDifferential γA f I γS hc hI hγ hpI F e W.unop n =
      stageLocalLinearDifferential γA f I γS hc hI hγ hpI F e V.unop n ≫
        ((AlgebraicGeometry.Scheme.AffineSheaf.affineInclusion (stageLift γA hpI f e)).op ⋙
          (stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1)).obj).map i := sorry

/-- Affine components of the stage sheaf differential. -/
noncomputable def stageBasisDifferential (n : ℕ) :
    (AlgebraicGeometry.Scheme.AffineSheaf.affineInclusion (stageLift γA hpI f e)).op ⋙
        (stageSheafTerm γA f I γS hc hI hγ hpI F e n).obj ⟶
      (AlgebraicGeometry.Scheme.AffineSheaf.affineInclusion (stageLift γA hpI f e)).op ⋙
        (stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1)).obj where
  app V := stageLocalLinearDifferential γA f I γS hc hI hγ hpI F e V.unop n
  naturality := fun _ _ i ↦
    stageBasisDifferential_naturality γA f I γS hc hI hγ hpI F e n i

/-- The actual sheaf-level A-linear differential of the stage coefficient. -/
noncomputable def stageSheafDifferential (n : ℕ) :
    stageSheafTerm γA f I γS hc hI hγ hpI F e n ⟶
      stageSheafTerm γA f I γS hc hI hγ hpI F e (n + 1) :=
  AlgebraicGeometry.Scheme.AffineSheaf.extend (stageLift γA hpI f e) _ _
    (stageBasisDifferential γA f I γS hc hI hγ hpI F e n)

/-- The crystalline connection on the stage coefficient, obtained by uniquely
extending the affine PD connections of the crystal. -/
noncomputable def stageConnection :
    asBaseSheaf (stageToY γA hpI f e ≫ f)
      (stageCoefficient γA f I γS hc hI hγ hpI F e) ⟶
      asBaseSheaf (stageToY γA hpI f e ≫ f)
        (oneFormTensor (stageToY γA hpI f e ≫ f)
          (stageCoefficient γA f I γS hc hI hγ hpI F e)) :=
  (AlgebraicGeometry.Scheme.Modules.DeRham.baseDegreeZero (stageToY γA hpI f e ≫ f)
      (stageCoefficient γA f I γS hc hI hγ hpI F e)).inv ≫
    stageSheafDifferential γA f I γS hc hI hγ hpI F e 0 ≫
      (AlgebraicGeometry.Scheme.Modules.DeRham.baseDegreeOne (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e)).hom

/-- The crystalline stage connection satisfies the sheaf Leibniz law. -/
theorem stageConnection_isConnection :
    IsConnection (stageToY γA hpI f e ≫ f)
      (stageCoefficient γA f I γS hc hI hγ hpI F e)
      (stageConnection γA f I γS hc hI hγ hpI F e) :=
  sorry

/-- The PD connection of a stage chart is integrable. -/
theorem stageConnection_integrable :
    stageConnection γA f I γS hc hI hγ hpI F e ≫
      (AlgebraicGeometry.Scheme.Modules.DeRham.baseDegreeOne (stageToY γA hpI f e ≫ f)
        (stageCoefficient γA f I γS hc hI hγ hpI F e)).inv ≫
      stageSheafDifferential γA f I γS hc hI hγ hpI F e 1 = 0 := by
  have hd : stageSheafDifferential γA f I γS hc hI hγ hpI F e 0 ≫
      stageSheafDifferential γA f I γS hc hI hγ hpI F e 1 = 0 := by
    apply AlgebraicGeometry.Scheme.AffineSheaf.hom_ext
    intro V
    change (stageSheafDifferential γA f I γS hc hI hγ hpI F e 0).hom.app (op V.1) ≫
      (stageSheafDifferential γA f I γS hc hI hγ hpI F e 1).hom.app (op V.1) = 0
    simp only [stageSheafDifferential, AlgebraicGeometry.Scheme.AffineSheaf.extend_affine,
      stageBasisDifferential]
    ext m
    change stageLocalDifferential γA f I γS hc hI hγ hpI F e V 1
      (stageLocalDifferential γA f I γS hc hI hγ hpI F e V 0 m) = 0
    exact DFunLike.congr_fun (stageLocalDifferential_comp γA f I γS hc hI hγ hpI F e V 0) m
  simp only [stageConnection, Category.assoc, Iso.hom_inv_id_assoc, hd, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The stage transition fixes the closed fibre inclusion. -/
theorem stageObjectStep_source_comm :
    𝟙 (smoothLift f I) ≫ (stageObject γA f I γS hc hI hpI (e + 1)).inclusion = (stageObject γA f I γS hc hI hpI e).inclusion ≫ stageStep γA hpI f e := by
  simpa only [stageObject, Category.id_comp] using
    (stageInclusion_step γA hpI f e I hI).symm

/-- The stage transition commutes with the base structure morphisms. -/
theorem stageObjectStep_base_comm :
    stageStep γA hpI f e ≫ (stageObject γA f I γS hc hI hpI (e + 1)).thickeningToBase = (stageObject γA f I γS hc hI hpI e).thickeningToBase := by
  change stageStep γA hpI f e ≫ (stageToY γA hpI f (e + 1) ≫ f) =
    stageToY γA hpI f e ≫ f
  rw [← Category.assoc, stageStep_toY]

/-- The stage transition pulls the larger-stage ideal into the smaller-stage ideal. -/
theorem stageObjectStep_ideal_compatible :
    (stageObject γA f I γS hc hI hpI (e + 1)).ideal.comap (stageStep γA hpI f e) ≤ (stageObject γA f I γS hc hI hpI e).ideal := by
  letI : IsClosedImmersion (stageObject γA f I γS hc hI hpI e).inclusion :=
    (stageObject γA f I γS hc hI hpI e).inclusion_isThickening.toIsClosedImmersion
  exact crystallineObject_comap_ker_le_of_square
    (stageObject γA f I γS hc hI hpI e).inclusion
    (stageObject γA f I γS hc hI hpI (e + 1)).inclusion
    (𝟙 (smoothLift f I)) (stageStep γA hpI f e)
    (stageObjectStep_source_comm γA f I γS hc hI hpI e)

set_option backward.isDefEq.respectTransparency false in
/-- The stage transition preserves the descended divided powers. -/
theorem stageObjectStep_dividedPowers_compatible :
    ∀ (V : (stageObject γA f I γS hc hI hpI (e + 1)).thickening.affineOpens) (W : (stageObject γA f I γS hc hI hpI e).thickening.affineOpens)
      (hVW : W.1 ≤ (stageStep γA hpI f e) ⁻¹ᵁ V.1),
    ((stageObject γA f I γS hc hI hpI (e + 1)).gamma V).IsDPMorphism ((stageObject γA f I γS hc hI hpI e).gamma W)
      ((stageStep γA hpI f e).appLE V.1 W.1 hVW).hom := by
  intro V W hVW
  apply DividedPowers.IsDPMorphism.of_comp γA _ _
    (Scheme.Hom.sectionsMap (stageToY γA hpI f (e + 1) ≫ f) V.1) _
    (stageDividedPowers_base_ideal γA f I hI hpI (e + 1) V).symm
    (stageDividedPowers_base_spec γA f I hI hpI (e + 1) V)
  have hmap : ((stageStep γA hpI f e).appLE V.1 W.1 hVW).hom.comp
      (Scheme.Hom.sectionsMap (stageToY γA hpI f (e + 1) ≫ f) V.1) =
      Scheme.Hom.sectionsMap (stageToY γA hpI f e ≫ f) W.1 := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫
      (stageToY γA hpI f (e + 1) ≫ f).appLE ⊤ V.1 le_top ≫
        (stageStep γA hpI f e).appLE V.1 W.1 hVW).hom = _
    rw [Scheme.Hom.appLE_comp_appLE]
    have h := stageObjectStep_base_comm γA f I γS hc hI hpI e
    change stageStep γA hpI f e ≫ (stageToY γA hpI f (e + 1) ≫ f) =
      stageToY γA hpI f e ≫ f at h
    rw [h]
  rw [hmap]
  exact stageDividedPowers_base_spec γA f I hI hpI e W

/-- The actual crystalline transition fixes the original closed fibre and
uses the spectrum of the stable quotient transition on the thickenings. -/
noncomputable def stageObjectStep :
    CrystallineObject.Hom (stageObject γA f I γS hc hI hpI e)
      (stageObject γA f I γS hc hI hpI (e + 1)) where
  source := 𝟙 _
  thickening := stageStep γA hpI f e
  source_comm := stageObjectStep_source_comm γA f I γS hc hI hpI e
  base_comm := stageObjectStep_base_comm γA f I γS hc hI hpI e
  ideal_compatible := stageObjectStep_ideal_compatible γA f I γS hc hI hpI e
  dividedPowers_compatible := stageObjectStep_dividedPowers_compatible γA f I γS hc hI hpI e

/-- Restrict the specified transition to the small crystalline category. -/
noncomputable def stageSmallStep :
    stageSmallObject γA f I γS hc hI hγ hpI e ⟶
      stageSmallObject γA f I γS hc hI hγ hpI (e + 1) :=
  ObjectProperty.homMk (stageObjectStep γA f I γS hc hI hpI e)

/-- The stage coefficient transition is precisely the crystal comparison,
not a chosen isomorphism between the coefficient modules. -/
noncomputable def stageCoefficientStep :
    (Scheme.Modules.pullback (stageStep γA hpI f e)).obj
        (stageCoefficient γA f I γS hc hI hγ hpI F (e + 1)) ≅
      stageCoefficient γA f I γS hc hI hγ hpI F e :=
  @asIso _ _ _ _ (F.comparison (stageSmallStep γA f I γS hc hI hγ hpI e))
    (CrystallineModuleSheaf.ModuleSheaf.IsCrystal.comparison_isIso _)

/-- The forward coefficient transition retains the supplied crystal's map. -/
theorem stageCoefficientStep_hom :
    (stageCoefficientStep γA f I γS hc hI hγ hpI F e).hom =
      F.comparison (stageSmallStep γA f I γS hc hI hγ hpI e) := rfl

end StageIndex

/-- Canonical identification between an iterated pullback to the smaller stage
and the direct pullback of an algebraized module. -/
noncomputable def reductionStep (FY : Y.Modules) (e : ℕ) :
    (Scheme.Modules.pullback (stageStep γA hpI f e)).obj
        ((Scheme.Modules.pullback (stageToY γA hpI f (e + 1))).obj FY) ≅
      (Scheme.Modules.pullback (stageToY γA hpI f e)).obj FY :=
  (Scheme.Modules.pullbackComp (stageStep γA hpI f e)
      (stageToY γA hpI f (e + 1))).app FY ≪≫
    (Scheme.Modules.pullbackCongr (stageStep_toY γA hpI f e)).app FY


/-- Compatible horizontal identifications with the genuine crystalline stage
coefficients. The index runs through a cofinal PD-stable tail e+N.
The coefficient isomorphisms may be chosen by algebraization; the quotient,
tensor, differential, and transition maps are fixed canonical constructions. -/
structure ReductionSystem (FY : Y.Modules)
    (nabla : asBaseSheaf f FY ⟶ asBaseSheaf f (oneFormTensor f FY)) where
  /-- The module quotient on each stage identifies with the crystal evaluation. -/
  coefficientIso (e : ℕ) :
    (Scheme.Modules.pullback (stageToY γA hpI f e)).obj FY ≅
      stageCoefficient γA f I γS hc hI hγ hpI F e
  /-- The same coefficient map induces the comparison of connection targets. -/
  horizontal (e : ℕ) :
    IsHorizontal f (stageToY γA hpI f e) FY
      (stageCoefficient γA f I γS hc hI hγ hpI F e) nabla
      (stageConnection γA f I γS hc hI hγ hpI F e) (coefficientIso e).hom
  /-- Identifications commute with the actual crystal restriction isomorphisms. -/
  compatible (e : ℕ) :
    (Scheme.Modules.pullback (stageStep γA hpI f e)).map (coefficientIso (e + 1)).hom ≫
        (stageCoefficientStep γA f I γS hc hI hγ hpI F e).hom =
      (reductionStep γA f hpI FY e).hom ≫ (coefficientIso e).hom

/-- Packages given coefficient identifications, horizontality, and transition
compatibility into a reduction system. -/
noncomputable def ReductionSystem.ofIsos (FY : Y.Modules)
    (nabla : asBaseSheaf f FY ⟶ asBaseSheaf f (oneFormTensor f FY))
    (coefficientIso : ∀ e : ℕ,
      (Scheme.Modules.pullback (stageToY γA hpI f e)).obj FY ≅
        stageCoefficient γA f I γS hc hI hγ hpI F e)
    (horizontal : ∀ e : ℕ,
      IsHorizontal f (stageToY γA hpI f e) FY
        (stageCoefficient γA f I γS hc hI hγ hpI F e) nabla
        (stageConnection γA f I γS hc hI hγ hpI F e) (coefficientIso e).hom)
    (compatible : ∀ e : ℕ,
      (Scheme.Modules.pullback (stageStep γA hpI f e)).map (coefficientIso (e + 1)).hom ≫
          (stageCoefficientStep γA f I γS hc hI hγ hpI F e).hom =
        (reductionStep γA f hpI FY e).hom ≫ (coefficientIso e).hom) :
    ReductionSystem γA f I γS hc hI hγ hpI F FY nabla where
  coefficientIso := coefficientIso
  horizontal := horizontal
  compatible := compatible

/-- The constructor retains the given family of coefficient identifications. -/
theorem ReductionSystem.ofIsos_coefficientIso (FY : Y.Modules)
    (nabla : asBaseSheaf f FY ⟶ asBaseSheaf f (oneFormTensor f FY))
    (coefficientIso : ∀ e : ℕ,
      (Scheme.Modules.pullback (stageToY γA hpI f e)).obj FY ≅
        stageCoefficient γA f I γS hc hI hγ hpI F e)
    (horizontal : ∀ e : ℕ,
      IsHorizontal f (stageToY γA hpI f e) FY
        (stageCoefficient γA f I γS hc hI hγ hpI F e) nabla
        (stageConnection γA f I γS hc hI hγ hpI F e) (coefficientIso e).hom)
    (compatible : ∀ e : ℕ,
      (Scheme.Modules.pullback (stageStep γA hpI f e)).map (coefficientIso (e + 1)).hom ≫
          (stageCoefficientStep γA f I γS hc hI hγ hpI F e).hom =
        (reductionStep γA f hpI FY e).hom ≫ (coefficientIso e).hom) :
    (ReductionSystem.ofIsos γA f I γS hc hI hγ hpI F FY nabla
        coefficientIso horizontal compatible).coefficientIso =
      coefficientIso :=
  rfl

/-- A reduction system supplies coefficient identifications, horizontality of
those identifications, and compatibility with crystalline transitions. -/
theorem ReductionSystem.spec {FY : Y.Modules}
    {nabla : asBaseSheaf f FY ⟶ asBaseSheaf f (oneFormTensor f FY)}
    (hred : ReductionSystem γA f I γS hc hI hγ hpI F FY nabla) (e : ℕ) :
    IsHorizontal f (stageToY γA hpI f e) FY
        (stageCoefficient γA f I γS hc hI hγ hpI F e) nabla
        (stageConnection γA f I γS hc hI hγ hpI F e) (hred.coefficientIso e).hom ∧
      ((Scheme.Modules.pullback (stageStep γA hpI f e)).map
            (hred.coefficientIso (e + 1)).hom ≫
          (stageCoefficientStep γA f I γS hc hI hγ hpI F e).hom =
        (reductionStep γA f hpI FY e).hom ≫ (hred.coefficientIso e).hom) :=
  ⟨hred.horizontal e, hred.compatible e⟩

end AlgebraicGeometry.Scheme.Crystalline.Complete
