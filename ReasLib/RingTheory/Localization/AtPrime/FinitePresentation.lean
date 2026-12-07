module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Exact
public import ReasLib.LinearAlgebra.QuotientByIdeal.Flat
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Ideal.Nakayama
public import ReasLib.RingTheory.RingHom.FinitePresentation.Algebra
public import ReasLib.RingTheory.Localization.AtPrime.Kernel
public import ReasLib.RingTheory.Localization.AtPrime.Quotient

/-!
# Finite-Presentation Localization Criterion at a Prime

This leaf owns the quotient-and-flatness criterion that turns a bijective map
after prime-complement localization and quotienting by a base ideal into
vanishing of the localized kernel, and hence into an isomorphism on a
principal-open neighbourhood.  The primitive comparison map is
`AlgHom.Localization.AtPrime.quotientMap`; no chapter-local localization
notation occurs in the public API.
-/

@[expose] public section

universe u v w

namespace AlgHom.Localization.AtPrime

variable {R : Type u} {S : Type v} {S' : Type w}
variable [CommRing R] [CommRing S] [CommRing S']
variable [Algebra R S] [Algebra R S']

/-- Tag `087P`: let `f : S → S'` be finitely presented and surjective over `R`.  If the map
on the prime-complement localizations modulo the extended base ideal `I` is bijective, the
localized kernel of `f` vanishes whenever the target localization is flat over `R`. -/
@[stacks 087P "prime-localized kernel vanishing from a quotient comparison"]
theorem kernel_subsingleton_of_quotientMap_bijective
    (f : S →ₐ[R] S') (I : Ideal R) (q : Ideal S) [q.IsPrime]
    (hfp : RingHom.FinitePresentation (f : S →+* S'))
    (hIq : Ideal.map (algebraMap R S) I ≤ q)
    (hsurj : Function.Surjective f)
    [Module.Flat R (Localization (Submonoid.map (f : S →+* S') q.primeCompl))]
    (hquot : Function.Bijective (quotientMap f q I)) :
    Subsingleton (LocalizedModule q.primeCompl (RingHom.ker (f : S →+* S'))) := by
  have hker : (RingHom.ker f.toRingHom).FG := by
    letI := f.toRingHom.toAlgebra
    letI : Algebra.FinitePresentation S S' := hfp
    exact Algebra.FinitePresentation.ker_fG_of_surjective
      (IsScalarTower.toAlgHom S S S') hsurj
  let L := Localization.AtPrime q
  let T := Localization (Submonoid.map f.toRingHom q.primeCompl)
  letI : Module.Flat R T :=
    inferInstanceAs (Module.Flat R
      (Localization (Submonoid.map (f : S →+* S') q.primeCompl)))
  let F : L →ₐ[R] T := map f q
  let K : Ideal L := RingHom.ker F.toRingHom
  let φ : K →ₗ[R] L := K.subtype.restrictScalars R
  let ψ : L →ₗ[R] T := F.toLinearMap
  have hsurj' : Function.Surjective ψ := map_surjective_of_surjective f q hsurj
  have hExact : Function.Exact φ ψ := by
    intro x
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.property⟩
  have hφq := LinearMap.quotientMapByIdeal_injective_of_exact_of_flat I φ ψ
    Subtype.val_injective hsurj' hExact
  have hnat (x : L ⧸ (I • (⊤ : Submodule R L))) :
      Ideal.Quotient.Map.idealQuotientEquiv (R := R) (S := T) I
          (ψ.quotientMapByIdeal I x) =
        quotientMap f q I
          (Ideal.Quotient.Map.idealQuotientEquiv (R := R) (S := L) I x) := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [LinearMap.quotientMapByIdeal_apply_mk,
        Ideal.Quotient.Map.idealQuotientEquiv_apply_mk,
        Ideal.Quotient.Map.idealQuotientEquiv_apply_mk, quotientMap_apply_mk]
      rfl
  have hψq : Function.Injective (ψ.quotientMapByIdeal I) := by
    intro x y hxy
    apply (Ideal.Quotient.Map.idealQuotientEquiv (R := R) (S := L) I).injective
    apply hquot.1
    rw [← hnat, ← hnat, hxy]
  have hgenR : I • (⊤ : Submodule R K) = ⊤ := by
    apply top_unique
    intro k _
    apply (Submodule.Quotient.mk_eq_zero (I • (⊤ : Submodule R K))).mp
    apply hφq
    apply hψq
    change Submodule.Quotient.mk (ψ (φ k)) = Submodule.Quotient.mk (ψ (φ 0))
    rw [show ψ (φ k) = 0 from k.property, map_zero, map_zero]
  have hKfg : K.FG := by
    change (RingHom.ker (IsLocalization.map T f.toRingHom
      q.primeCompl.le_comap_map : L →+* T)).FG
    rw [IsLocalization.ker_map T f.toRingHom rfl]
    exact hker.map _
  letI : Module.Finite L K := Module.Finite.of_fg hKfg
  have hgen : (⊤ : Submodule L K) ≤
      Ideal.map (algebraMap R L) I • (⊤ : Submodule L K) := by
    intro k _
    change k ∈ (Ideal.map (algebraMap R L) I •
      (⊤ : Submodule L K)).restrictScalars R
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top, hgenR]
    trivial
  have hIjac : Ideal.map (algebraMap R L) I ≤ (⊥ : Ideal L).jacobson := by
    apply le_trans ?_ (IsLocalRing.maximalIdeal_le_jacobson _)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q L]
    rw [IsScalarTower.algebraMap_eq R S L, ← Ideal.map_map]
    exact Ideal.map_mono hIq
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
    (Ideal.map (algebraMap R L) I) (⊤ : Submodule L K) Module.Finite.fg_top hgen hIjac
  have hzero (k : K) : k = 0 := by
    exact (Submodule.mem_bot L).mp (hbot ▸ (Submodule.mem_top : k ∈ (⊤ : Submodule L K)))
  letI : Subsingleton K := ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  exact ⟨fun x y => (kernelEquiv f q).injective (Subsingleton.elim _ _)⟩

/-- Tag `087P`: under the quotient-and-flatness criterion at `q`, the algebra map `f` becomes
bijective after localizing away from one element outside `q`. -/
@[stacks 087P "principal-open bijectivity from a prime-local quotient comparison"]
theorem exists_notMem_awayMap_bijective_of_quotientMap_bijective
    (f : S →ₐ[R] S') (I : Ideal R) (q : Ideal S) [q.IsPrime]
    (hfp : RingHom.FinitePresentation (f : S →+* S'))
    (hIq : Ideal.map (algebraMap R S) I ≤ q)
    (hsurj : Function.Surjective f)
    [Module.Flat R (Localization (Submonoid.map (f : S →+* S') q.primeCompl))]
    (hquot : Function.Bijective (quotientMap f q I)) :
    ∃ g : S, g ∉ q ∧ Function.Bijective (Localization.awayMapₐ f g) := by
  have hker : (RingHom.ker f.toRingHom).FG := by
    letI := f.toRingHom.toAlgebra
    letI : Algebra.FinitePresentation S S' := hfp
    exact Algebra.FinitePresentation.ker_fG_of_surjective
      (IsScalarTower.toAlgHom S S S') hsurj
  letI : Module.Finite S (RingHom.ker f.toRingHom) := Module.Finite.of_fg hker
  letI : Subsingleton (LocalizedModule q.primeCompl (RingHom.ker f.toRingHom)) :=
    kernel_subsingleton_of_quotientMap_bijective f I q hfp hIq hsurj hquot
  obtain ⟨g, hg, hzero⟩ := LocalizedModule.exists_subsingleton_away
    (M := RingHom.ker f.toRingHom) q
  refine ⟨g, hg, ?_, ?_⟩
  · change Function.Injective (Localization.awayMap f.toRingHom g)
    rw [Localization.awayMap_injective_iff]
    intro x hx
    obtain ⟨s, hs, heq⟩ := (LocalizedModule.subsingleton_iff.mp hzero)
      (⟨x, hx⟩ : RingHom.ker f.toRingHom)
    obtain ⟨n, rfl⟩ := hs
    exact ⟨n, congrArg Subtype.val heq⟩
  · change Function.Surjective (Localization.awayMap f.toRingHom g)
    rw [Localization.awayMap_surjective_iff]
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, 0, by simp⟩

end AlgHom.Localization.AtPrime
