module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}}

/-- The kernel of restriction to a principal open is elementwise power torsion. -/
theorem exists_pow_smul_eq_zero_of_restrict_eq_zero
    (M : (Spec R).Modules) [M.IsQuasicoherent] (f : R)
    (s : Γ(M, ⊤))
    (hs : M.presheaf.map (PrimeSpectrum.basicOpen f).leTop.op s = 0) :
    ∃ n : ℕ, f ^ n • s = 0 := by
  let φ := ((modulesSpecToSheaf.obj M).obj.map
    (PrimeSpectrum.basicOpen f).leTop.op).hom
  haveI : IsLocalizedModule (.powers f) φ :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers f) φ).mp hs
  exact ⟨n, hn⟩

/-- For a quasi-coherent module on an affine scheme, vanishing after restriction to
the basic open defined by a global section makes every global section torsion for
the corresponding scalar action. -/
theorem exists_pow_smul_eq_zero_of_isZero_restrict
    (M : (Spec R).Modules) [M.IsQuasicoherent]
    (f : Γ(Spec R, ⊤))
    (hM : IsZero (M.restrict ((Spec R).basicOpen f).ι)) :
    ∀ s : Γ(M, ⊤), ∃ n : ℕ, f ^ n • s = 0 := by
  intro s
  have hz : ∀ t : Γ(M, (Spec R).basicOpen f), t = 0 := by
    intro t
    let e : Γ(M.restrict ((Spec R).basicOpen f).ι, ⊤) ≅
        Γ(M, (Spec R).basicOpen f) :=
      M.restrictAppIso _ _ ≪≫ M.presheaf.mapIso (eqToIso (by simp)).op
    have h := hM.eq_of_src (𝟙 _) 0
    have ht := congrArg (fun k => k.app ⊤ (e.inv t)) h
    have ht' : e.inv t = 0 := by simpa using ht
    have he := congrArg (fun x => e.hom x) ht'
    simpa using he
  rw [basicOpen_eq_of_affine'] at hz
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero_of_restrict_eq_zero M
    ((Scheme.ΓSpecIso R).hom f) s (by
      exact hz _)
  refine ⟨n, ?_⟩
  have htop : (⊤ : (Spec R).Opens).leTop = 𝟙 _ := Subsingleton.elim _ _
  simpa [smul_Spec_def, ← map_pow, htop] using hn

end AlgebraicGeometry.Scheme.Modules
