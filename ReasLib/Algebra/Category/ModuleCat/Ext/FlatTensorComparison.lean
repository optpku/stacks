module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.Ext.FlatBaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
import ReasLib.Algebra.Category.ModuleCat.Ext.TensorComparison
public import ReasLib.Algebra.Module.IdealPower.BaseChange
import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat scalar extension for Hom and Ext

@stack 087R

This leaf owns the concrete scalar-extension comparison maps used by Lemma 15.66.4.
Each map first applies exact extension of scalars, then uses the extension-restriction
adjunction and the canonical tensor model of scalar extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct

universe u

namespace CategoryTheory.ModuleCat.Ext.FlatTensorComparison

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

set_option maxHeartbeats 5000000

/-- Extension of scalars preserves the zero morphism in the Hom comparison. -/
theorem homImage_zero (M N : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R S)).map (0 : M ⟶ N) = 0 := by
  simp only [Functor.map_zero]
-- Proof strategy: use that extension of scalars is an additive functor and hence preserves the
-- zero morphism.

/-- Extension of scalars preserves addition in the Hom comparison. -/
theorem homImage_add (M N : ModuleCat R) (g h : M ⟶ N) :
    (ModuleCat.extendScalars (algebraMap R S)).map (g + h) =
      (ModuleCat.extendScalars (algebraMap R S)).map g +
        (ModuleCat.extendScalars (algebraMap R S)).map h := by
  simp only [Functor.map_add]
-- Proof strategy: apply additivity of `ModuleCat.extendScalars` to the pair `g`, `h`.

/-- The additive map on Hom groups induced by extension of scalars. -/
@[stacks 087R "Hom image under scalar extension"]
noncomputable def homImage (M N : ModuleCat R) :
    (M ⟶ N) →+
      ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
        (ModuleCat.extendScalars (algebraMap R S)).obj N) :=
  { toFun := (ModuleCat.extendScalars (algebraMap R S)).map
    map_zero' := homImage_zero M N
    map_add' := homImage_add M N }

/-- The Hom image commutes with the restricted `R`-scalar action. -/
theorem homImage_commutes (M N : ModuleCat R) (r : R) :
    AddCommGrpCat.ofHom (homImage (R := R) (S := S) M N) ≫
        ((ModuleCat.restrictScalars (algebraMap R S)).obj
          (ModuleCat.of S
            ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
              (ModuleCat.extendScalars (algebraMap R S)).obj N))).smul r =
      (ModuleCat.of R (M ⟶ N)).smul r ≫
        AddCommGrpCat.ofHom (homImage (R := R) (S := S) M N) := sorry
-- Proof strategy: evaluate both sides on a morphism and use the explicit tensor model for
-- extension of scalars to identify extension of `r • f` with `algebraMap R S r • map f`.

/-- The restriction-side Hom comparison before adjunction. -/
@[stacks 087R "restriction-side Hom comparison"]
noncomputable def homComparisonAdjoint (M N : ModuleCat R) :
    ModuleCat.of R (M ⟶ N) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S
          ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
            (ModuleCat.extendScalars (algebraMap R S)).obj N)) :=
  ModuleCat.homMk
    (AddCommGrpCat.ofHom (homImage (R := R) (S := S) M N))
    (homImage_commutes (R := R) (S := S) M N)

/-- The Hom comparison on the categorical extension-of-scalars object. -/
@[stacks 087R "categorical Hom base-change comparison"]
noncomputable def homComparisonCore (M N : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (ModuleCat.of R (M ⟶ N)) ⟶
      ModuleCat.of S
        ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
          (ModuleCat.extendScalars (algebraMap R S)).obj N) :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv
    (ModuleCat.of R (M ⟶ N))
    (ModuleCat.of S
      ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
        (ModuleCat.extendScalars (algebraMap R S)).obj N))).symm
      (homComparisonAdjoint (R := R) (S := S) M N)

/-- The canonical Hom base-change comparison `S ⊗[R] Hom_R(M, N) → Hom_S(S ⊗ M, S ⊗ N)`. -/
@[stacks 087R "Hom base-change comparison"]
noncomputable def homComparison (M N : ModuleCat R) :
    ModuleCat.of S (TensorProduct R S (M ⟶ N)) ⟶
      ModuleCat.of S
        ((ModuleCat.extendScalars (algebraMap R S)).obj M ⟶
          (ModuleCat.extendScalars (algebraMap R S)).obj N) :=
  (ModuleCat.ExtendScalars.tensorIso
    (R := R) (S := S) (ModuleCat.of R (M ⟶ N))).inv ≫
      homComparisonCore (R := R) (S := S) M N

/-- The direct flat Ext image commutes with the restricted `R`-scalar action. -/
theorem extImage_commutes (M N : ModuleCat R) (hf : (algebraMap R S).Flat)
    (i : ℕ) (r : R) :
    AddCommGrpCat.ofHom
        (ModuleCat.Ext.FlatBaseChange.map (algebraMap R S) M N hf i) ≫
        ((ModuleCat.restrictScalars (algebraMap R S)).obj
          (ModuleCat.of S
            (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
              ((ModuleCat.extendScalars (algebraMap R S)).obj N) i))).smul r =
      (ModuleCat.of R (Ext M N i)).smul r ≫
        AddCommGrpCat.ofHom
          (ModuleCat.Ext.FlatBaseChange.map (algebraMap R S) M N hf i) := sorry
-- Proof strategy: specialize target naturality of `FlatBaseChange.map` to scalar multiplication
-- by `r` and rewrite extension of that scalar as multiplication by `algebraMap R S r`.

/-- The restriction-side Ext comparison before adjunction. -/
@[stacks 087R "restriction-side Ext comparison"]
noncomputable def extComparisonAdjoint (M N : ModuleCat R)
    (hf : (algebraMap R S).Flat) (i : ℕ) :
    ModuleCat.of R (Ext M N i) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj
        (ModuleCat.of S
          (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
            ((ModuleCat.extendScalars (algebraMap R S)).obj N) i)) :=
  ModuleCat.homMk
    (AddCommGrpCat.ofHom
      (ModuleCat.Ext.FlatBaseChange.map (algebraMap R S) M N hf i))
    (fun r : R => extImage_commutes (R := R) (S := S) M N hf i r)

/-- The Ext comparison on the categorical extension-of-scalars object. -/
@[stacks 087R "categorical Ext base-change comparison"]
noncomputable def extComparisonCore (M N : ModuleCat R)
    (hf : (algebraMap R S).Flat) (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (ModuleCat.of R (Ext M N i)) ⟶
      ModuleCat.of S
        (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
          ((ModuleCat.extendScalars (algebraMap R S)).obj N) i) :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv
    (ModuleCat.of R (Ext M N i))
    (ModuleCat.of S
      (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
        ((ModuleCat.extendScalars (algebraMap R S)).obj N) i))).symm
      (extComparisonAdjoint (R := R) (S := S) M N hf i)

/-- The canonical Ext base-change comparison `S ⊗[R] Ext_R^i(M, N) → Ext_S^i(S ⊗ M, S ⊗ N)`. -/
@[stacks 087R "Ext base-change comparison"]
noncomputable def extComparison (M N : ModuleCat R)
    (hf : (algebraMap R S).Flat) (i : ℕ) :
    ModuleCat.of S (TensorProduct R S (Ext M N i)) ⟶
      ModuleCat.of S
        (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
          ((ModuleCat.extendScalars (algebraMap R S)).obj N) i) :=
  (ModuleCat.ExtendScalars.tensorIso
    (R := R) (S := S) (ModuleCat.of R (Ext M N i))).inv ≫
      extComparisonCore (R := R) (S := S) M N hf i

/-- The specified comparison sends `1 ⊗ x` to the direct flat Ext image. -/
theorem extComparison_tmul_one (M N : ModuleCat R)
    (hf : (algebraMap R S).Flat) (i : ℕ) (x : Ext M N i) :
    extComparison M N hf i ((1 : S) ⊗ₜ[R] x) =
      ModuleCat.Ext.FlatBaseChange.map (algebraMap R S) M N hf i x := by
  have h := congrArg (fun f => f x)
    (((ModuleCat.extendRestrictScalarsAdj (algebraMap R S)).homEquiv
      (ModuleCat.of R (Ext M N i))
      (ModuleCat.of S
        (Ext ((ModuleCat.extendScalars (algebraMap R S)).obj M)
          ((ModuleCat.extendScalars (algebraMap R S)).obj N) i))).apply_symm_apply
      (extComparisonAdjoint M N hf i))
  exact h

/-- Lemma 15.66.4 (1): flat finite-presentation Hom base change is invertible. -/
@[stacks 087R "Lemma 15.66.4 (1)"]
theorem homComparison_isIso_of_finitePresentation
    (M N : ModuleCat R) [Module.FinitePresentation R M]
    (hf : (algebraMap R S).Flat) : IsIso (homComparison (R := R) (S := S) M N) := sorry
-- Proof strategy: factor `homComparison` through the 087Q tensor-Hom comparison with tensor
-- factor `S`, then use the extension-restriction adjunction and the canonical tensor model of
-- extension of scalars; every remaining factor is an isomorphism.

/-- Lemma 15.66.4 (2): flat pseudo-coherent Ext base change is invertible below the coherence
bound. -/
@[stacks 087R "Lemma 15.66.4 (2)"]
theorem extComparison_isIso_of_isMPseudoCoherent
    (M N : ModuleCat R) (m i : ℕ) (hf : (algebraMap R S).Flat)
    (hM : M.IsMPseudoCoherent (-(m : ℤ))) (hi : i < m) :
    IsIso (extComparison (R := R) (S := S) M N hf i) := sorry
-- Proof strategy: factor the comparison as the 087Q Ext tensor comparison followed by the
-- canonical flat-base-change equivalence, and apply pseudo-coherence in degree `i < m`.

/-- Lemma 15.66.4, final assertion: over a Noetherian ring, finite-source Ext base change is
invertible in every degree. -/
@[stacks 087R "Lemma 15.66.4, final assertion"]
theorem extComparison_isIso_of_isNoetherianRing_of_finite
    [IsNoetherianRing R] (M N : ModuleCat R) [Module.Finite R M]
    (hf : (algebraMap R S).Flat) (i : ℕ) :
    IsIso (extComparison (R := R) (S := S) M N hf i) := sorry
-- Proof strategy: over a Noetherian ring a finite module is `(-m)`-pseudo-coherent for every
-- natural cutoff `m`; apply `extComparison_isIso_of_isMPseudoCoherent` with `m = i + 1`.

/-- For a finitely generated ideal, vanishing of an element on every principal open
in the ideal implies annihilation by one power of the ideal. No finiteness of the
ambient module is needed. -/
theorem mem_primaryComponent_of_local_tensor_zero
    {E : Type u} [AddCommGroup E] [Module R E]
    (J : Ideal R) (hJ : J.FG) (x : E)
    (hloc : ∀ g ∈ J,
      (1 : Localization.Away g) ⊗ₜ[R] x = 0) :
    x ∈ Ideal.primaryComponent E J := by
  let A : Ideal R := (LinearMap.toSpanSingleton R E x).ker
  have hJA : J ≤ A.radical := by
    intro g hg
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
      (TensorProduct.mk R (Localization.Away g) E 1)).mp (hloc g hg)
    obtain ⟨n, hn⟩ := t.property
    refine ⟨n, ?_⟩
    change g ^ n • x = 0
    change (t : R) • x = 0 at ht
    rwa [← hn] at ht
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJA hJ
  rw [Ideal.primaryComponent_mem]
  refine ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  exact fun a => hn a.property

/-- The specified flat tensor unit detects zero on the ideal-power torsion
part of any module, by 05EC. -/
theorem eq_zero_of_mem_primaryComponent_of_tensor_zero
    {E : Type u} [AddCommGroup E] [Module R E]
    (J : Ideal R) (hJ : J.FG) (hf : (algebraMap R S).Flat)
    (hquot : Function.Bijective ((algebraMap R S).quotientByIdeal J))
    (x : E) (hx : x ∈ Ideal.primaryComponent E J)
    (hS : (1 : S) ⊗ₜ[R] x = 0) : x = 0 := by
  have halg : (algebraMap R S).toAlgebra = ‹Algebra R S› := toAlgebra_algebraMap
  have hinj := (Ideal.primaryComponent.baseChangeUnit_bijective
    (algebraMap R S) J E hJ hf hquot).1
  have h : Ideal.primaryComponent.baseChangeUnit (algebraMap R S) J E ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    have hformula := Ideal.primaryComponent.baseChangeUnit_apply
      (algebraMap R S) J E ⟨x, hx⟩
    have hS' : let _ : Algebra R S := (algebraMap R S).toAlgebra
        (1 : S) ⊗ₜ[R] x = 0 := by
      dsimp only
      rw [halg]
      exact hS
    exact hformula.trans hS'
  have hz := hinj (h.trans (map_zero _).symm)
  exact congrArg Subtype.val hz

/-- Ordinary Ext² zero detection for a finite source over a Noetherian ring.
The same class vanishes after the specified scalar extensions to every `R_g`
with `g ∈ J` and to `S`. The source module need not be ideal-power torsion. -/
theorem extTwoElement_eq_zero_of_localizations_of_finite
    [IsNoetherianRing R] (M N : ModuleCat R) [Module.Finite R M]
    (J : Ideal R) (hJ : J.FG) (hf : (algebraMap R S).Flat)
    (hquot : Function.Bijective ((algebraMap R S).quotientByIdeal J))
    (x : Ext M N 2)
    (hloc : ∀ g ∈ J, ModuleCat.Ext.FlatBaseChange.map
      (algebraMap R (Localization.Away g)) M N
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers g))) 2 x = 0)
    (hS : ModuleCat.Ext.FlatBaseChange.map (algebraMap R S) M N hf 2 x = 0) :
    x = 0 := by
  have tensor_zero {T : Type u} [CommRing T] [Algebra R T]
      (hT : (algebraMap R T).Flat)
      (hx : ModuleCat.Ext.FlatBaseChange.map (algebraMap R T) M N hT 2 x = 0) :
      (1 : T) ⊗ₜ[R] x = 0 := by
    letI := extComparison_isIso_of_isNoetherianRing_of_finite M N hT 2
    apply (ModuleCat.mono_iff_injective (extComparison M N hT 2)).mp inferInstance
    change extComparison M N hT 2 ((1 : T) ⊗ₜ[R] x) =
      extComparison M N hT 2 0
    rw [extComparison_tmul_one, map_zero]
    exact hx
  apply eq_zero_of_mem_primaryComponent_of_tensor_zero J hJ hf hquot x
  · apply mem_primaryComponent_of_local_tensor_zero J hJ x
    intro g hg
    exact tensor_zero _ (hloc g hg)
  · exact tensor_zero hf hS

end CategoryTheory.ModuleCat.Ext.FlatTensorComparison
