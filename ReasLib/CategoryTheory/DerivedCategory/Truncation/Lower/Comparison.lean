module

public import ReasLib.CategoryTheory.DerivedCategory.Homology.Conservative
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived-Limit Comparisons for the Lower Truncation Tower

The data-bearing `Comparison` is a direct specialization of the neutral
`HomotopyLimit.Comparison` structure. Its proposition-valued companion
`Comparison.Exists` is the appropriate interface when downstream code
only needs the existence of compatible derived-limit data. Neither public
surface expands a chosen product presentation.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

/-- Stacks 0H72: concrete data of a compatible map from a derived object to a
derived limit of its lower derived-truncation tower. -/
@[stacks 0H72]
abbrev Comparison (K : DerivedCategory 𝒜) {L : DerivedCategory 𝒜}
    (c : K ⟶ L) : Type _ :=
  HomotopyLimit.Comparison (cone K) c

/-- Stacks 0H72: the proposition that a morphism is compatible with some
derived-limit presentation of the lower derived-truncation tower. -/
@[stacks 0H72]
def Comparison.Exists (K : DerivedCategory 𝒜) {L : DerivedCategory 𝒜}
    (c : K ⟶ L) : Prop :=
  Nonempty (Comparison K c)

namespace Comparison.Exists

/-- A product of the standard lower-truncation stages supplies a compatible
comparison, with every projection equal to the canonical truncation map after
composition. The comparison and its presentation remain existential. -/
@[stacks 0H72]
theorem exists_specified (K : DerivedCategory 𝒜) [HasProduct (tower K).family] :
    ∃ (L : DerivedCategory 𝒜) (c : K ⟶ L) (C : Comparison K c),
      ∀ n : ℕ, c ≫ C.presentation.stageProjection n =
        (DerivedCategory.TStructure.t.truncGEπ (index n)).app K := by
  obtain ⟨L, c, C, hC⟩ := HomotopyLimit.Comparison.exists_of_hasProduct (cone K)
  exact ⟨L, c, C, hC⟩

/-- The standard lower-truncation tower has a compatible comparison whenever
its product exists. No source comparison is assumed or selected. -/
@[stacks 0H72]
theorem exists_comparison (K : DerivedCategory 𝒜) [HasProduct (tower K).family] :
    ∃ (L : DerivedCategory 𝒜) (c : K ⟶ L), Comparison.Exists K c := by
  obtain ⟨L, c, C, _⟩ := exists_specified K
  exact ⟨L, c, ⟨C⟩⟩

/- A compatible comparison whose target map is an isomorphism can be transported
to the identity on its source.  The result is kept proposition-valued: the
presentation is eliminated only inside this proof, while the displayed stage
equations remain available to callers through the existential witness. -/
@[stacks 0H72]
theorem identity_of_isIso {K L : DerivedCategory 𝒜} {c : K ⟶ L}
    (hc : Comparison.Exists K c) [IsIso c] :
    ∃ C : Comparison K (𝟙 K),
      ∀ n : ℕ, C.presentation.stageProjection n = (cone K).π.app (op n) := by
  obtain ⟨C⟩ := hc
  let e : L ≅ K := (asIso c).symm
  let P : HomotopyLimit.Presentation (tower K) K :=
    C.presentation.ofObjectIso e
  refine ⟨HomotopyLimit.Comparison.ofPresentation P ?_, ?_⟩
  · intro n
    change 𝟙 K ≫ P.stageProjection n = (cone K).π.app (op n)
    rw [Category.id_comp, HomotopyLimit.Presentation.ofObjectIso_stageProjection]
    simpa [e, cone] using C.comp_stageProjection n
  · intro n
    change P.stageProjection n = (cone K).π.app (op n)
    rw [HomotopyLimit.Presentation.ofObjectIso_stageProjection]
    simpa [e, cone] using C.comp_stageProjection n

/- The bare existence interface is the projection-specified construction above
with its equations forgotten. -/
@[stacks 0H72]
theorem identity {K L : DerivedCategory 𝒜} {c : K ⟶ L}
    (hc : Comparison.Exists K c) [IsIso c] :
    Comparison.Exists K (𝟙 K) := by
  obtain ⟨C, _⟩ := identity_of_isIso hc
  exact ⟨C⟩

/-- A compatible lower-truncation comparison ensures that its target is a
homotopy limit of the canonical lower derived-truncation tower. The concrete
presentation remains owned by `Comparison`. -/
@[stacks 0H72]
theorem isOf {K L : DerivedCategory 𝒜} {c : K ⟶ L}
    (hc : Comparison.Exists K c) :
    HomotopyLimit.IsOf (tower K) L := by
  obtain ⟨C⟩ := hc
  exact C.isOf

/-- Stacks 0H72: two compatible maps from the same derived object to derived
limits of its lower derived-truncation tower are simultaneously isomorphisms. -/
@[stacks 0H72]
theorem isIso_iff {K L L' : DerivedCategory 𝒜} {c : K ⟶ L} {c' : K ⟶ L'}
    (hc : Comparison.Exists K c) (hc' : Comparison.Exists K c') :
    IsIso c ↔ IsIso c' := sorry

end Comparison.Exists

end CategoryTheory.DerivedCategory.Truncation.Lower
