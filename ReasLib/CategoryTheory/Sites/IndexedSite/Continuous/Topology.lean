module

public import ReasLib.CategoryTheory.Sites.IndexedSite
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous

/-!
# Continuity for the topologies associated to indexed sites

The presieve image of an indexed site has covering pullback families, but need
not satisfy `Precoverage.IsStableUnderBaseChange`: that condition tests every
indexed presentation and every choice of pullbacks. Thus the stronger hypotheses
of `Functor.Precoverage.IsContinuous.toGrothendieck` cannot be inferred here.
We use the same Mathlib sheaf criterion directly on the associated coverages.
No global pullbacks or relations between the universes are required.
-/

@[expose] public section

universe w uC uD vC vD

namespace CategoryTheory.PreZeroHypercover

open Limits

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {u : C ⥤ D}
variable {J : ∀ target : C, Set (PreZeroHypercover.{w} target)}
variable {K : ∀ target : D, Set (PreZeroHypercover.{w} target)}
variable [IsSite J] [IsSite K]

/-- The presieve image has the factoring pullbacks used by Mathlib's
coverage construction, witnessed by a selected indexed pullback family. -/
theorem IsSite.presieveImage_hasFactoringPullbacks
    (coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)) [IsSite coverings] :
    (presieveImage coverings).HasFactoringPullbacks where
  exists_factors := by
    intro target target' base R hR
    obtain ⟨family, hfamily, rfl⟩ := hR
    obtain ⟨objects, first, second, hpullback, hcover⟩ :=
      IsSite.base_change family hfamily base
    let pulled : PreZeroHypercover.{w} target' := ⟨family.I₀, objects, first⟩
    refine ⟨pulled.presieve₀, ⟨pulled, hcover, rfl⟩, ?_⟩
    rintro _ _ ⟨i⟩
    exact ⟨family.X i, second i, family.f i, family.presieve₀_f i,
      (hpullback i).w.symm⟩

/-- Continuity on the presieve images induces Mathlib continuity on their
associated Grothendieck topologies. Only the pullbacks of covering arrows
are needed; arbitrary presentations need not be selected coverings. -/
theorem isContinuous_toGrothendieck
    (h : Functor.Precoverage.IsContinuous u (presieveImage J) (presieveImage K)) :
    Functor.IsContinuous u (presieveImage J).toGrothendieck
      (presieveImage K).toGrothendieck := by
  letI := IsSite.presieveImage_isSite (coverings := J)
  letI := IsSite.presieveImage_hasFactoringPullbacks J
  letI := IsSite.presieveImage_hasFactoringPullbacks K
  let JC := Precoverage.HasFactoringPullbacks.toCoverage (presieveImage J)
  let KC := Precoverage.HasFactoringPullbacks.toCoverage (presieveImage K)
  change Functor.IsContinuous u JC.toPrecoverage.toGrothendieck
    KC.toPrecoverage.toGrothendieck
  rw [Coverage.toGrothendieck_toPrecoverage JC, Coverage.toGrothendieck_toPrecoverage KC]
  refine ⟨?_⟩
  rintro ⟨P, hP⟩
  rw [isSheaf_iff_isSheaf_of_type] at hP
  rw [Presieve.isSheaf_coverage] at hP ⊢
  intro target R hR
  haveI : R.HasPairwisePullbacks :=
    (presieveImage J).hasPairwisePullbacks_of_mem hR
  haveI : u.PreservesPairwisePullbacks R := by
    refine ⟨?_⟩
    intro Y Z f g hf hg
    haveI : HasPullback f g :=
      Presieve.HasPairwisePullbacks.has_pullbacks hf hg
    exact h.preservesPullback hR hg f
  rw [Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks]
  exact hP _ (h.toLeComap target hR)

end CategoryTheory.PreZeroHypercover
