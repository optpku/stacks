module

import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Grassmannian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.RingTheory.Flatness.LocallyFree.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Affine criteria for finite local freeness of scheme modules

This leaf compares the standard module properties of an `R`-module with the corresponding
properties of its associated quasi-coherent module on `Spec R`.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped TensorProduct
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] TopCat.addCommGrpHasWeakSheafifyOver
  TopCat.addCommGrpWEqualsLocallyBijectiveOver TopCat.addCommGrpWEqualsLocallyBijectiveSelf
  TopCat.addCommGrpWEqualsLocallyBijective in
/-- A finite global generating family of an associated sheaf gives finite generation of
the original module. The epimorphism is reflected through the native tilde functor. -/
theorem module_finite_of_tilde_generatingSections
    {R : CommRingCat.{u}} (M : ModuleCat R)
    (G : (tilde M).GeneratingSections) [G.IsFiniteType] : Module.Finite R M := by
  classical
  let p : ModuleCat.of R (G.I →₀ R) ⟶ M :=
    (tilde.functor R).preimage ((tildeFinsupp G.I).hom ≫ G.π)
  have hp : (tilde.functor R).map p = (tildeFinsupp G.I).hom ≫ G.π :=
    (tilde.functor R).map_preimage _
  haveI : Epi G.π := G.epi
  haveI : Epi (tildeFinsupp (R := R) G.I).hom := by infer_instance
  haveI : Epi ((tilde.functor R).map p) := by
    rw [hp, epi_comp_iff_of_epi]
    exact G.epi
  haveI : Epi p := (tilde.functor R).epi_of_epi_map inferInstance
  exact Module.Finite.of_surjective p.hom ((ModuleCat.epi_iff_surjective p).mp inferInstance)

attribute [-instance] TopCat.addCommGrpHasWeakSheafifyOver
  TopCat.addCommGrpWEqualsLocallyBijectiveOver in
/-- Finite module generators give a finite local generating family for the associated sheaf.
The relations may be arbitrary; only the generator index is used for finite type. -/
theorem tilde_isFiniteType_of_module_finite
    {R : CommRingCat.{u}} (M : ModuleCat R) [h : Module.Finite R M] :
    SheafOfModules.IsFiniteType (tilde M) := by
  classical
  letI : ∀ U : (Spec R).Opens,
      HasWeakSheafify ((Opens.grothendieckTopology (Spec R)).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  letI : ∀ U : (Spec R).Opens,
      ((Opens.grothendieckTopology (Spec R)).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨s, hs⟩ := h
  let P := presentationTilde M (s : Set M) hs
    (LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M))) (Submodule.span_eq _)
  refine ⟨P.generators.localGeneratorsData, ⟨fun U ↦ ⟨?_⟩⟩⟩
  change Finite s
  infer_instance

/-- The associated module sheaf `M^~` on `Spec R` is of finite type exactly when
the `R`-module `M` is finite. -/
@[stacks 01PB]
theorem tilde_isFiniteType_iff_module_finite
    {R : CommRingCat.{u}} (M : ModuleCat R) :
    SheafOfModules.IsFiniteType (tilde M) ↔ Module.Finite R M := sorry

/-- The associated module sheaf `M^~` on `Spec R` is of finite presentation
exactly when the `R`-module `M` is finitely presented. -/
@[stacks 01PC]
theorem tilde_isFinitePresentation_iff_module_finitePresentation
    {R : CommRingCat.{u}} (M : ModuleCat R) :
    SheafOfModules.IsFinitePresentation (tilde M) ↔ Module.FinitePresentation R M := sorry

attribute [-instance] TopCat.addCommGrpHasWeakSheafifyOver
  TopCat.addCommGrpWEqualsLocallyBijectiveOver in
/-- The associated module sheaf of a finitely presented module is finitely presented. -/
instance instIsFinitePresentationTilde
    {R : CommRingCat.{u}} (M : ModuleCat R) [Module.FinitePresentation R M] :
    SheafOfModules.IsFinitePresentation (tilde M) := by
  classical
  letI : ∀ U : (Spec R).Opens,
      HasWeakSheafify ((Opens.grothendieckTopology (Spec R)).over U)
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  letI : ∀ U : (Spec R).Opens,
      ((Opens.grothendieckTopology (Spec R)).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun U ↦ inferInstance
  obtain ⟨s, hs, t, ht⟩ := Module.FinitePresentation.out (R := R) (M := M)
  let P := presentationTilde M (s : Set M) hs (t : Set (s →₀ R)) ht
  refine ⟨P.quasicoherentData, ⟨fun U ↦ ⟨⟨?_⟩, ⟨?_⟩⟩⟩⟩
  · change Finite s
    infer_instance
  · change Finite t
    infer_instance

/-- The associated module sheaf `M^~` on `Spec R` is flat exactly when the
`R`-module `M` is flat. -/
@[stacks 05P0]
theorem tilde_isFlat_iff_module_flat
    {R : CommRingCat.{u}} (M : ModuleCat R) :
    SheafOfModules.IsFlat (X := (Spec R).toRingedSpace) (tilde M) ↔
      Module.Flat R M := sorry

/-- The associated module sheaf `M^~` on `Spec R` is locally free exactly
when the `R`-module `M` is locally free. -/
@[stacks 05JM]
theorem tilde_isLocallyFree_iff_module_locallyFree
    {R : CommRingCat.{u}} (M : ModuleCat R) :
    SheafOfModules.IsLocallyFree
      (J := Opens.grothendieckTopology (Spec R).toRingedSpace)
      (R := (Spec R).toRingedSpace.ringCatSheaf) (tilde M) ↔
      Module.LocallyFree R M := sorry

/-- The associated module sheaf `M^~` on `Spec R` is finite locally free
exactly when the `R`-module `M` is finite locally free. -/
@[stacks 05JM]
theorem tilde_isFiniteLocallyFree_iff_module_finiteLocallyFree
    {R : CommRingCat.{u}} (M : ModuleCat R) :
    SheafOfModules.IsFiniteLocallyFree (tilde M) ↔
      Module.FiniteLocallyFree R M := sorry

/-- Restriction to the fixed affine presentation `D(f) ≅ Spec R_f`, with its explicit
inverse restriction functor. -/
private def basicOpenRestrictionEquivalence {R : CommRingCat.{u}} (f : R) :
    (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen f)).Modules ≌
      (Spec (.of (Localization.Away f))).Modules :=
  let e := (basicOpenIsoSpecAway (R := R) f).symm
  CategoryTheory.Equivalence.mk (restrictFunctor e.hom) (restrictFunctor e.inv)
    (restrictFunctorId.symm ≪≫
      restrictFunctorCongr e.inv_hom_id.symm ≪≫ restrictFunctorComp e.inv e.hom)
    ((restrictFunctorComp e.hom e.inv).symm ≪≫
      restrictFunctorCongr e.hom_inv_id ≪≫ restrictFunctorId)

/-- Standard coordinates for the associated sheaf of a finite free module. -/
private def tildeFinFreeIso (R : CommRingCat.{u}) (r : ℕ) :
    tilde (ModuleCat.of R (Fin r → R)) ≅
      (SheafOfModules.freeFin r : (Spec R).Modules) :=
  (tilde.functor R).mapIso
    (((Finsupp.linearEquivFunOnFinite R R (Fin r)).symm.trans
      (Finsupp.domLCongr (Equiv.ulift.symm))).toModuleIso) ≪≫ tildeFinsupp _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A rank-`r` trivialization on `D(f)` is exactly a rank-`r` basis of `M_f`.
The comparison uses restriction to `Spec R_f`, affine change of rings, and the
canonical localization/tensor-product equivalence. -/
theorem tilde_basicOpen_free_iff
    {R : CommRingCat.{u}} (M : ModuleCat R) (f : R) (r : ℕ) :
    Nonempty ((tilde M).over (PrimeSpectrum.basicOpen f) ≅ SheafOfModules.freeFin r) ↔
      Nonempty ((LocalizedModule.Away f M) ≃ₗ[Localization.Away f]
        (Fin r → Localization.Away f)) := by
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
  let S := CommRingCat.of (Localization.Away f)
  let φ : R ⟶ S := CommRingCat.ofHom (algebraMap R (Localization.Away f))
  let e := basicOpenIsoSpecAway (R := R) f
  let E := (overEquiv U).trans (basicOpenRestrictionEquivalence f)
  let η : E.functor.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
    (restrictFunctor e.inv).mapIso (U.sheafOfModulesEquivOverUnit (Spec R).ringCatSheaf) ≪≫
      restrictUnitIso e.inv
  let c : E.functor.obj ((tilde M).over U) ≅
      tilde (ModuleCat.of S (LocalizedModule.Away f M)) :=
    (restrictFunctor e.inv).mapIso ((overFunctorEquiv U).app (tilde M)) ≪≫
      ((restrictFunctorComp e.inv U.ι).app (tilde M)).symm ≪≫
      (restrictFunctorCongr (show e.inv ≫ U.ι = Spec.map φ by
        simp [e, U, φ, basicOpenIsoSpecAway])).app (tilde M) ≪≫
      (restrictFunctorIsoPullback (Spec.map φ)).app (tilde M) ≪≫
      (tilde.ChangeOfRings.Pullback.iso φ).app M ≪≫
      (tilde.functor S).mapIso (by
        let T := (ModuleCat.restrictScalars φ.hom).obj (ModuleCat.of S S)
        let j : T ≃ₗ[R] Localization.Away f :=
          { toFun := id
            invFun := id
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := by
              intro a b
              exact (Algebra.smul_def (R := R) (A := Localization.Away f) a b).symm }
        let t : (ModuleCat.extendScalars φ.hom).obj M ≃ₗ[S]
            (Localization.Away f ⊗[R] M) :=
          { (TensorProduct.congr j (LinearEquiv.refl R M)).toAddEquiv with
            map_smul' := by
              intro a x
              induction x using TensorProduct.induction_on with
              | zero => simp
              | tmul b m => rfl
              | add x y hx hy =>
                  change (TensorProduct.congr j (LinearEquiv.refl R M)) (a • (x + y)) =
                    a • (TensorProduct.congr j (LinearEquiv.refl R M)) (x + y)
                  simp only [smul_add, map_add]
                  exact congrArg₂ (· + ·) hx hy }
        exact (t.trans (LocalizedModule.equivTensorProduct (.powers f) M).symm).toModuleIso)
  let d : tilde (ModuleCat.of S (Fin r → S)) ≅
      E.functor.obj (SheafOfModules.freeFin r) :=
    tildeFinFreeIso S r ≪≫ SheafOfModules.mapFreeIso E.functor _ η.symm
  constructor
  · rintro ⟨a⟩
    exact ⟨((tilde.fullyFaithfulFunctor (R := S)).preimageIso
      (c.symm ≪≫ E.functor.mapIso a ≪≫ d.symm)).toLinearEquiv⟩
  · rintro ⟨a⟩
    exact ⟨E.functor.preimageIso (c ≪≫ (tilde.functor S).mapIso a.toModuleIso ≪≫ d)⟩

/-- The fixed-rank module convention agrees with finite projectivity and stalk rank. -/
theorem module_finiteLocallyFreeOfRank_iff_finite_projective_rankAtStalk
    {R : CommRingCat.{u}} (M : ModuleCat R) (r : ℕ) :
    Module.FiniteLocallyFreeOfRank R M r ↔
      Module.Finite R M ∧ Module.Projective R M ∧
        ∀ p, Module.rankAtStalk (R := R) M p = r := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, he⟩ := h.exists_standardOpen_cover
    have hfree : Module.FiniteLocallyFree R M := by
      refine ⟨s, hs, fun f hf ↦ ?_⟩
      obtain ⟨e⟩ := he f hf
      exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm⟩
    letI := hfree.finite
    letI := hfree.projective
    refine ⟨hfree.finite, hfree.projective, fun p ↦ ?_⟩
    obtain ⟨f, hf, hfp⟩ : ∃ f ∈ s, f ∉ p.asIdeal := by
      by_contra! hn
      exact p.isPrime.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr hn))
    obtain ⟨q, hq⟩ : p ∈ Set.range
        (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      exact hfp
    obtain ⟨e⟩ := he f hf
    haveI : Nontrivial (Localization.Away f) := q.nontrivial
    rw [← hq, ← Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (.powers f) M),
      congrFun (Module.rankAtStalk_eq_of_equiv e) q]
    simp
  · rintro ⟨hfinite, hprojective, hrank⟩
    letI := hfinite
    letI := hprojective
    letI := Module.finitePresentation_of_projective R M
    let s : Set R := {f | Nonempty ((LocalizedModule.Away f M) ≃ₗ[Localization.Away f]
      (Fin r → Localization.Away f))}
    have hlocal (p : PrimeSpectrum R) : ∃ f ∈ s, p ∈ PrimeSpectrum.basicOpen f := by
      letI : Module.Free (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M) := Module.free_of_flat_of_isLocalRing
      let b := Module.finBasisOfFinrankEq (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) (hrank p)
      obtain ⟨f, hf, b', _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
        p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M)
        (Localization.AtPrime p.asIdeal) b
      exact ⟨f, ⟨b'.equivFun⟩, hf⟩
    refine ⟨s, ?_, fun f hf ↦ hf⟩
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro p _
    obtain ⟨f, hf, hp⟩ := hlocal p
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨f, TopologicalSpace.Opens.mem_iSup.mpr ⟨hf, hp⟩⟩

/-- The affine fixed-rank criterion in the finite-projective convention used by Mathlib's
`Module.Grassmannian`. -/
theorem tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank
    {R : CommRingCat.{u}} (M : ModuleCat R) (r : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank r (tilde M) ↔
      Module.FiniteLocallyFreeOfRank R M r := by
  classical
  constructor
  · intro h
    letI := h
    let s : Set R := {f | Nonempty
      ((tilde M).over (PrimeSpectrum.basicOpen f) ≅ SheafOfModules.freeFin r)}
    have hlocal (p : PrimeSpectrum R) : ∃ f ∈ s, p ∈ PrimeSpectrum.basicOpen f := by
      obtain ⟨U, hpU, ⟨e⟩⟩ :=
        SheafOfModules.IsFiniteLocallyFreeOfRank.exists_neighborhood r (tilde M) p
      obtain ⟨V, ⟨f, rfl⟩, hpV, hVU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpU
      let a := homOfLE hVU
      let F := SheafOfModules.overMap (Spec R).ringCatSheaf a
      refine ⟨f, ⟨?_⟩, hpV⟩
      exact ((SheafOfModules.overFunctorMap (Spec R).ringCatSheaf a).app (tilde M)).symm ≪≫
        F.mapIso e ≪≫
          (SheafOfModules.mapFreeIso F _ (SheafOfModules.overMapUnitIso a).symm).symm
    refine ⟨s, ?_, fun f hf ↦ (tilde_basicOpen_free_iff M f r).mp hf⟩
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro p _
    obtain ⟨f, hf, hp⟩ := hlocal p
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨f, TopologicalSpace.Opens.mem_iSup.mpr ⟨hf, hp⟩⟩
  · intro h
    obtain ⟨s, hs, he⟩ := h.exists_standardOpen_cover
    apply (SheafOfModules.IsFiniteLocallyFreeOfRank.iff_exists_neighborhood r (tilde M)).mpr
    intro p
    obtain ⟨f, hf, hp⟩ : ∃ f ∈ s, f ∉ p.asIdeal := by
      by_contra! hn
      exact p.isPrime.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr hn))
    exact ⟨PrimeSpectrum.basicOpen f, hp, (tilde_basicOpen_free_iff M f r).mpr (he f hf)⟩

/-- The affine fixed-rank criterion in the finite-projective convention used by Mathlib's
`Module.Grassmannian`. In particular, the rank is the rank of the quotient module. -/
theorem tilde_isFiniteLocallyFreeOfRank_iff_finite_projective_rankAtStalk
    {R : CommRingCat.{u}} (M : ModuleCat R) (r : ℕ) :
    SheafOfModules.IsFiniteLocallyFreeOfRank r (tilde M) ↔
      Module.Finite R M ∧ Module.Projective R M ∧
        ∀ p, Module.rankAtStalk (R := R) M p = r := by
  rw [tilde_isFiniteLocallyFreeOfRank_iff_module_finiteLocallyFreeOfRank,
    module_finiteLocallyFreeOfRank_iff_finite_projective_rankAtStalk]

end AlgebraicGeometry.Scheme.Modules
