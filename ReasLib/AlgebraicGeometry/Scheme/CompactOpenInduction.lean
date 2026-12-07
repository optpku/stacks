module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Compact-open induction on schemes

This module gives an induction principle reducing a property of quasi-compact
opens on a quasi-compact, quasi-separated scheme to affine opens and unions
with an affine open. It is a scheme-facing specialization of
`AlgebraicGeometry.compact_open_induction_on`.
-/

@[expose] public section

open AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- A property of quasi-compact opens on a quasi-compact, quasi-separated scheme
follows from the affine case and the union step with an affine open. -/
theorem separated_compactOpen_induction {X : Scheme.{u}} [X.IsSeparated]
    (P : X.Opens → Prop)
    (h_affine : ∀ U : X.affineOpens, P U)
    (h_union : ∀ (U : X.Opens), IsCompact (U : Set X) → ∀ V : X.affineOpens,
      P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (W : X.Opens) (hW : IsCompact (W : Set X)) : P W := by
  have hbot : P ⊥ := h_affine ⟨⊥, isAffineOpen_bot X⟩
  have hstrong : P W ∧ ∀ V : X.affineOpens, P (W ⊓ V) := by
    apply compact_open_induction_on (P := fun S ↦ P S ∧
      ∀ V : X.affineOpens, P (S ⊓ V)) W hW
    · exact ⟨hbot, fun V ↦ by simpa using hbot⟩
    · intro S hS U hP
      refine ⟨h_union S hS U hP.1 (h_affine U) (hP.2 U), ?_⟩
      intro V
      let UV : X.affineOpens := ⟨U.1 ⊓ V.1, U.2.inf V.2⟩
      have hc : IsCompact ((S ⊓ V.1 : X.Opens) : Set X) :=
        QuasiSeparatedSpace.inter_isCompact _ _ S.isOpen hS V.1.isOpen V.2.isCompact
      have hlast : P ((S ⊓ V.1) ⊓ UV.1) := by
        simpa [UV, inf_assoc, inf_left_comm, inf_comm] using hP.2 UV
      have h := h_union (S ⊓ V.1) hc UV (hP.2 V) (h_affine UV) hlast
      simpa only [UV, inf_sup_right] using h
  exact hstrong.1

lemma openImmersion_image_sup {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U V : X.Opens) : f ''ᵁ (U ⊔ V) = f ''ᵁ U ⊔ f ''ᵁ V :=
  Opens.ext (Set.image_union f (U : Set X) (V : Set X))

lemma openImmersion_image_inf {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (U V : X.Opens) : f ''ᵁ (U ⊓ V) = f ''ᵁ U ⊓ f ''ᵁ V :=
  Opens.ext (Set.image_inter f.isEmbedding.injective)

/-- A property satisfying the affine and union hypotheses holds on every compact open. -/
theorem compactOpen_induction_principle
    (P : X.Opens → Prop)
    (h_affine : ∀ U : X.affineOpens, P U)
    (h_union : ∀ (U : X.Opens), IsCompact (U : Set X) → ∀ V : X.affineOpens,
      P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    ∀ (U : X.Opens), IsCompact (U : Set X) → P U := by
  intro W hW
  have hlocal (V : X.affineOpens) (T : V.1.toScheme.Opens)
      (hT : IsCompact (T : Set V.1.toScheme)) : P (V.1.ι ''ᵁ T) := by
    letI : IsAffine V.1.toScheme := V.2
    apply separated_compactOpen_induction (fun S ↦ P (V.1.ι ''ᵁ S)) _ _ T hT
    · intro A
      exact h_affine ⟨V.1.ι ''ᵁ A.1, A.2.image_of_isOpenImmersion V.1.ι⟩
    · intro S hS A hPS hPA hPSA
      have hc : IsCompact ((V.1.ι ''ᵁ S : X.Opens) : Set X) :=
        hS.image V.1.ι.continuous
      have h := h_union (V.1.ι ''ᵁ S) hc
        ⟨V.1.ι ''ᵁ A.1, A.2.image_of_isOpenImmersion V.1.ι⟩ hPS hPA (by
          simpa only [openImmersion_image_inf] using hPSA)
      simpa only [openImmersion_image_sup] using h
  refine compact_open_induction_on (P := P) W hW ?_ ?_
  · exact h_affine ⟨⊥, isAffineOpen_bot X⟩
  · intro S hS V hPS
    apply h_union S hS V hPS (h_affine V)
    have hc : IsCompact ((V.1.ι ⁻¹ᵁ S : V.1.toScheme.Opens) : Set V.1.toScheme) := by
      apply V.1.ι.isEmbedding.isCompact_iff.mpr
      change IsCompact (V.1.ι '' (V.1.ι ⁻¹' (S : Set X)))
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact QuasiSeparatedSpace.inter_isCompact _ _ S.isOpen hS V.1.isOpen V.2.isCompact
    have h := hlocal V (V.1.ι ⁻¹ᵁ S) hc
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm] using h

/-- Under the induction hypotheses, the property holds for the whole scheme. -/
theorem compactOpen_induction_principle_top
    (P : X.Opens → Prop)
    (h_affine : ∀ U : X.affineOpens, P U)
    (h_union : ∀ (U : X.Opens), IsCompact (U : Set X) → ∀ V : X.affineOpens,
      P U → P V → P (U ⊓ V) → P (U ⊔ V)) :
    P (⊤ : X.Opens) := by
  exact compactOpen_induction_principle P h_affine h_union ⊤
    (isCompact_univ : IsCompact (Set.univ : Set X))

end AlgebraicGeometry.Scheme
