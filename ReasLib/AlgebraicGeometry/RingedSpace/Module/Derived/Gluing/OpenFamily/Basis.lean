module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily.Finite
import Mathlib.Tactic.CrossRefAttribute

/-!
# BBD gluing on an overlap-generating open cover

The source theorem applies to arbitrary covering families that generate their pairwise
intersections.  The declarations in `Basis` expose those source hypotheses directly, and
the `_of_isBasis` declarations below retain the topological-basis convenience form.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily

variable {X : RingedSpace.{u}} {𝓑 : Set (Opens X.carrier)}

/-- The remaining existence case of BBD gluing, when no finite subfamily covers the space.
The proof requires the transfinite induction and increasing-union gluing of 0D6C. -/
theorem existsRealization_of_no_finite_subcover (G : Gluing.OpenFamily X 𝓑)
    (hcover : sSup 𝓑 = ⊤) (hoverlap : GeneratesOverlaps X 𝓑)
    (hneg : G.NegativeSelfExtVanishing)
    (hinfinite : ¬ ∃ s : Finset (Opens X.carrier),
      (∀ U ∈ s, U ∈ 𝓑) ∧ iSup (fun U : s => (U : Opens X.carrier)) = ⊤) :
    G.HasRealization := sorry

/-- Existence in the BBD gluing lemma for an arbitrary overlap-generating open cover. -/
@[stacks 0D6C "existence in the BBD gluing lemma"]
theorem existsRealization (G : Gluing.OpenFamily X 𝓑)
    (hcover : sSup 𝓑 = ⊤) (hoverlap : GeneratesOverlaps X 𝓑)
    (hneg : G.NegativeSelfExtVanishing) : G.HasRealization := by
  classical
  by_cases hfinite : ∃ s : Finset (Opens X.carrier),
      (∀ U ∈ s, U ∈ 𝓑) ∧ iSup (fun U : s => (U : Opens X.carrier)) = ⊤
  · obtain ⟨s, hmem, hs⟩ := hfinite
    exact FiniteCover.existsRealization G (fun U : s => (U : Opens X.carrier))
      (fun U => hmem U U.property) hs hoverlap hneg
  · exact existsRealization_of_no_finite_subcover G hcover hoverlap hneg hfinite

/-- Theorem 20.45.8 (BBD gluing lemma), at the source cover and overlap hypotheses. -/
@[stacks 0D6C "BBD gluing lemma for derived modules"]
theorem existsUnique (G : Gluing.OpenFamily X 𝓑)
    (hcover : sSup 𝓑 = ⊤) (hoverlap : GeneratesOverlaps X 𝓑)
    (hneg : G.NegativeSelfExtVanishing) :
    G.HasRealization ∧
      ∀ {K L : ModuleDerived X} (R : G.Realization K) (S : G.Realization L),
        ∃! e : K ≅ L, IsCompatibleIso R S e := by
  exact ⟨existsRealization G hcover hoverlap hneg,
    fun R S => existsUniqueIso G hcover hoverlap hneg R S⟩

namespace Basis

private theorem sourceHypotheses (h𝓑 : Opens.IsBasis 𝓑) :
    sSup 𝓑 = ⊤ ∧ GeneratesOverlaps X 𝓑 := by
  have hgen (U : Opens X.carrier) :
      U ≤ sSup {V : Opens X.carrier | V ∈ 𝓑 ∧ V ≤ U} := by
    obtain ⟨S, hS, hU⟩ := Opens.isBasis_iff_cover.mp h𝓑 U
    rw [hU]
    exact sSup_le fun V hV => le_sSup ⟨hS hV, le_sSup hV⟩
  constructor
  · exact top_unique ((hgen ⊤).trans (sSup_le_sSup fun _ h => h.1))
  · intro U V _ _
    exact le_antisymm (hgen (U ⊓ V)) (sSup_le fun _ h => h.2)

/-- BBD gluing for a topological basis, obtained from the source cover and overlap hypotheses. -/
@[stacks 0D6C "BBD gluing lemma for derived modules"]
theorem existsUnique (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing) :
    G.HasRealization ∧
      ∀ {K L : ModuleDerived X} (R : G.Realization K) (S : G.Realization L),
        ∃! e : K ≅ L, OpenFamily.IsCompatibleIso R S e := by
  exact OpenFamily.existsUnique G (sourceHypotheses h𝓑).1 (sourceHypotheses h𝓑).2 hneg

/-- Existence component for a topological basis. -/
@[stacks 0D6C "existence in the BBD gluing lemma"]
theorem existsRealization (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing) : G.HasRealization := by
  exact OpenFamily.existsRealization G (sourceHypotheses h𝓑).1 (sourceHypotheses h𝓑).2 hneg

/-- Uniqueness component for a topological basis. -/
@[stacks 0D6C "uniqueness in the BBD gluing lemma"]
theorem existsUniqueIso (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing)
    {K L : ModuleDerived X} (R : G.Realization K) (S : G.Realization L) :
    ∃! e : K ≅ L, OpenFamily.IsCompatibleIso R S e := by
  exact OpenFamily.existsUniqueIso G (sourceHypotheses h𝓑).1 (sourceHypotheses h𝓑).2 hneg R S

/-- BBD gluing specialized to a topological basis. -/
@[stacks 0D6C "basiswise BBD gluing lemma for derived modules"]
theorem existsUnique_of_isBasis (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing) :
    G.HasRealization ∧
      ∀ {K L : ModuleDerived X} (R : G.Realization K) (S : G.Realization L),
        ∃! e : K ≅ L, OpenFamily.IsCompatibleIso R S e := by
  exact existsUnique G h𝓑 hneg

/-- Existence specialized to a topological basis. -/
@[stacks 0D6C "basiswise BBD gluing realization"]
theorem existsRealization_of_isBasis (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing) : G.HasRealization := by
  exact existsRealization G h𝓑 hneg

/-- Unique compatible isomorphism specialized to a topological basis. -/
@[stacks 0D6C "basiswise BBD gluing unique isomorphism"]
theorem existsUniqueIso_of_isBasis (G : Gluing.OpenFamily X 𝓑) (h𝓑 : Opens.IsBasis 𝓑)
    (hneg : G.NegativeSelfExtVanishing)
    {K L : ModuleDerived X} (R : G.Realization K) (S : G.Realization L) :
    ∃! e : K ≅ L, OpenFamily.IsCompatibleIso R S e := by
  exact existsUniqueIso G h𝓑 hneg R S

end Basis

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.OpenFamily

end
