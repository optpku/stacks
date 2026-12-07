module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import ReasLib.CategoryTheory.Sites.PrecoverageSite

@[expose] public section

universe w v u

namespace CategoryTheory

open Category Limits

variable {C : Type u} [Category.{v} C]

namespace PreZeroHypercover

/-- The precoverage presented by a selected collection of indexed families.

This is the canonical presieve image of an indexed site.  It keeps exactly the
presieves represented by selected families; no saturation or quotient by
isomorphism is taken here.
-/
def presieveImage
    (coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)) : Precoverage C where
  coverings target :=
    {R | ∃ family : PreZeroHypercover.{w} target,
      family ∈ coverings target ∧ family.presieve₀ = R}

/-- A presieve belongs to the image precisely when a selected family presents it. -/
@[simp] theorem mem_presieveImage_iff
    {coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)}
    {target : C} {R : Presieve target} :
    R ∈ presieveImage coverings target ↔
      ∃ family : PreZeroHypercover.{w} target,
        family ∈ coverings target ∧ family.presieve₀ = R := Iff.rfl

/-- A selected collection of indexed families is a site when it contains isomorphisms,
is closed under indexed refinement, and admits covering pullback families. -/
class IsSite (coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)) : Prop where
  has_isos : ∀ {S T : C} (f : S ⟶ T) [IsIso f],
    ∃ (indexType : Type w) (_ : Unique indexType),
      ({ I₀ := indexType, X := fun _ => S, f := fun _ => f } : PreZeroHypercover T) ∈
        coverings T
  locality : ∀ {target : C} (family : PreZeroHypercover.{w} target),
    family ∈ coverings target →
      ∀ (refinements : ∀ index, PreZeroHypercover.{w} (family.X index)),
        (∀ index, refinements index ∈ coverings (family.X index)) →
          family.bind refinements ∈ coverings target
  base_change : ∀ {target target' : C} (family : PreZeroHypercover.{w} target),
    family ∈ coverings target → (base : target' ⟶ target) →
      ∃ (pullbackObj : family.I₀ → C)
        (first : ∀ index, pullbackObj index ⟶ target')
        (second : ∀ index, pullbackObj index ⟶ family.X index),
        (∀ index, IsPullback (first index) (second index) base (family.f index)) ∧
          ({ I₀ := family.I₀, X := pullbackObj, f := first } :
            PreZeroHypercover target') ∈ coverings target'

/-- The three axioms defining a selected indexed-family site are equivalent to `IsSite`. -/
theorem IsSite.iff {coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)} :
    IsSite coverings ↔
      (∀ {S T : C} (f : S ⟶ T) [IsIso f],
        ∃ (indexType : Type w) (_ : Unique indexType),
          ({ I₀ := indexType, X := fun _ => S, f := fun _ => f } :
            PreZeroHypercover T) ∈ coverings T) ∧
        (∀ {target : C} (family : PreZeroHypercover.{w} target),
          family ∈ coverings target →
            ∀ (refinements : ∀ index, PreZeroHypercover.{w} (family.X index)),
              (∀ index, refinements index ∈ coverings (family.X index)) →
                family.bind refinements ∈ coverings target) ∧
        (∀ {target target' : C} (family : PreZeroHypercover.{w} target),
          family ∈ coverings target → (base : target' ⟶ target) →
            ∃ (pullbackObj : family.I₀ → C)
              (first : ∀ index, pullbackObj index ⟶ target')
              (second : ∀ index, pullbackObj index ⟶ family.X index),
              (∀ index, IsPullback (first index) (second index) base (family.f index)) ∧
                ({ I₀ := family.I₀, X := pullbackObj, f := first } :
                  PreZeroHypercover target') ∈ coverings target') := by
  constructor
  · intro h
    exact ⟨h.has_isos, h.locality, h.base_change⟩
  · rintro ⟨has_isos, locality, base_change⟩
    exact { has_isos, locality, base_change }

/-- Replacing each component of a selected family by an isomorphic object gives
a covering presieve, without requiring the new indexed presentation to be selected. -/
theorem IsSite.presieveImage_mem_of_iso
    {coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)} [IsSite coverings]
    {target : C} (family : PreZeroHypercover.{w} target) (hfamily : family ∈ coverings target)
    (objects : family.I₀ → C) (e : ∀ i, objects i ≅ family.X i) :
    Presieve.ofArrows objects (fun i ↦ (e i).hom ≫ family.f i) ∈
      presieveImage coverings target := by
  classical
  choose indices unique hcover using fun i ↦ IsSite.has_isos (coverings := coverings) (e i).hom
  letI (i : family.I₀) : Unique (indices i) := unique i
  let refinements (i : family.I₀) : PreZeroHypercover.{w} (family.X i) :=
    { I₀ := indices i, X := fun _ ↦ objects i, f := fun _ ↦ (e i).hom }
  refine ⟨family.bind refinements, IsSite.locality family hfamily refinements hcover, ?_⟩
  refine le_antisymm ?_ ?_
  · rintro _ _ ⟨⟨i, j⟩⟩
    exact ⟨i⟩
  · rintro _ _ ⟨i⟩
    change Presieve.ofArrows
      (fun ij : Σ i, (refinements i).I₀ ↦ (refinements ij.1).X ij.2)
      (fun ij ↦ (refinements ij.1).f ij.2 ≫ family.f ij.1)
      ((e i).hom ≫ family.f i)
    exact Presieve.ofArrows.mk
      (Y := fun ij : Σ i, (refinements i).I₀ ↦ (refinements ij.1).X ij.2)
      (f := fun ij ↦ (refinements ij.1).f ij.2 ≫ family.f ij.1)
      (Sigma.mk i (default : (refinements i).I₀))

/-- An indexed-family site presents a site precoverage on its presieve image.

Passing to presieves forgets repeated occurrences of the same arrow, so no
converse from the weaker presieve site axioms is asserted.
-/
theorem IsSite.presieveImage_isSite
    {coverings : ∀ target : C, Set (PreZeroHypercover.{w} target)}
    [IsSite coverings] :
    (presieveImage coverings).IsSite where
  toHasIsos := ⟨by
    intro S T f _
    obtain ⟨indices, unique, hcover⟩ := IsSite.has_isos (coverings := coverings) f
    letI := unique
    exact ⟨⟨indices, fun _ ↦ S, fun _ ↦ f⟩, hcover, Presieve.ofArrows_of_unique _⟩
  ⟩
  toHasPullbacks := ⟨by
    intro U V R base hR
    obtain ⟨family, hfamily, rfl⟩ := hR
    obtain ⟨objects, first, second, hpullback, _⟩ := IsSite.base_change family hfamily base
    refine ⟨?_⟩
    rintro _ _ ⟨i⟩
    exact (hpullback i).flip.hasPullback
  ⟩
  toIsStableUnderBind := ⟨by
    intro U R hR S hS
    obtain ⟨family, hfamily, rfl⟩ := hR
    choose refinements hcover heq using fun i ↦ hS (family.f i) (family.presieve₀_f i)
    refine ⟨family.bind refinements, IsSite.locality family hfamily refinements hcover, ?_⟩
    refine le_antisymm ?_ ?_
    · rintro _ _ ⟨⟨i, j⟩⟩
      exact Presieve.bind_comp _ (family.presieve₀_f i)
        (by rw [← heq i]; exact (refinements i).presieve₀_f j)
    · rintro _ _ ⟨_, g, _, ⟨i⟩, hg, rfl⟩
      rw [← heq i] at hg
      obtain ⟨j⟩ := hg
      change Presieve.ofArrows
        (fun ij : Σ i, (refinements i).I₀ ↦ (refinements ij.1).X ij.2)
        (fun ij ↦ (refinements ij.1).f ij.2 ≫ family.f ij.1)
        ((refinements i).f j ≫ family.f i)
      exact Presieve.ofArrows.mk
        (Y := fun ij : Σ i, (refinements i).I₀ ↦ (refinements ij.1).X ij.2)
        (f := fun ij ↦ (refinements ij.1).f ij.2 ≫ family.f ij.1) (Sigma.mk i j)
  ⟩
  toIsStableUnderPullbackArrows := ⟨by
    intro U V base R _ hR
    obtain ⟨family, hfamily, rfl⟩ := hR
    obtain ⟨objects, first, second, hpullback, hcover⟩ := IsSite.base_change family hfamily base
    let chosen : PreZeroHypercover.{w} V := ⟨family.I₀, objects, first⟩
    let e (i : family.I₀) : pullback (family.f i) base ≅ objects i :=
      ((hpullback i).flip.isoPullback).symm
    have h := IsSite.presieveImage_mem_of_iso chosen hcover
      (fun i ↦ pullback (family.f i) base) e
    have heq : (fun i ↦ (e i).hom ≫ first i) = (fun i ↦ pullback.snd (family.f i) base) := by
      funext i
      exact (hpullback i).flip.isoPullback_inv_snd
    rw [heq, Presieve.ofArrows_pullback] at h
    exact h
  ⟩

end PreZeroHypercover

namespace Precoverage

/-- The four Mathlib stability classes give the selected-precoverage site
interface used by ReasLib.  This is a Prop-only bridge; it introduces no
chosen pullback or other data.
-/
instance instIsSite_ofStable (J : Precoverage C) [J.HasIsos] [J.HasPullbacks]
    [J.IsStableUnderBaseChange] [J.IsStableUnderComposition] : J.IsSite where
  toHasIsos := inferInstance
  toHasPullbacks := inferInstance
  toIsStableUnderBind := ⟨by
    intro X R hR Ti hTi
    obtain ⟨ι, Z, g, rfl⟩ := R.exists_eq_ofArrows
    choose κ W p hp using fun ⦃Y⦄ (f : Y ⟶ X) hf ↦ (Ti f hf).exists_eq_ofArrows
    have hbind : (Presieve.ofArrows Z g).bind Ti =
        .ofArrows (fun ij : Σ i, κ (g i) ⟨i⟩ ↦ W _ _ ij.2)
          (fun ij ↦ p _ _ ij.2 ≫ g ij.1) := by
      apply le_antisymm
      · rintro T u ⟨S, v, w, ⟨i⟩, hv, rfl⟩
        rw [hp] at hv
        obtain ⟨j⟩ := hv
        exact .mk <| Sigma.mk (β := fun i : ι ↦ κ (g i) ⟨i⟩) i j
      · rintro T u ⟨ij⟩
        use Z ij.1, p (g ij.1) ⟨ij.1⟩ ij.2, g ij.1, ⟨ij.1⟩
        rw [hp]
        exact ⟨⟨_⟩, rfl⟩
    rw [hbind]
    refine J.comp_mem_coverings (Y := fun (i : ι) (j : κ (g i) ⟨i⟩) ↦ W _ _ j)
      (g := fun i j ↦ p _ _ j) _ hR fun i ↦ ?_
    rw [← hp]
    exact hTi _ _
  ⟩
  toIsStableUnderPullbackArrows := ⟨by
    intro U V f R _ hR
    exact J.pullbackArrows_mem f hR
  ⟩

end Precoverage

namespace PreZeroHypercover

/-- A precoverage induces a selected indexed-family site under its standard stability axioms. -/
instance IsSite.ofPrecoverage (J : Precoverage C) [J.HasIsos] [J.HasPullbacks]
    [J.IsStableUnderBaseChange] [J.IsStableUnderComposition] :
    IsSite (fun target => { family : PreZeroHypercover.{w} target | family.presieve₀ ∈ J target }) where
  has_isos f := by
    refine ⟨PUnit, inferInstance, ?_⟩
    change Presieve.ofArrows (fun _ : PUnit => _) (fun _ => f) ∈ J _
    simpa only [PreZeroHypercover.presieve₀, Presieve.ofArrows_pUnit] using
      J.mem_coverings_of_isIso f
  locality family hfamily refinements hrefinements :=
    J.comp_mem_coverings family.f hfamily (fun i ↦ (refinements i).f) hrefinements
  base_change family hfamily base := by
    letI := J.hasPullbacks_of_mem base hfamily
    refine ⟨(fun i ↦ pullback (family.f i) base), (fun i ↦ pullback.snd _ _),
      (fun i ↦ pullback.fst _ _), (fun i ↦ (IsPullback.of_hasPullback _ _).flip), ?_⟩
    exact J.mem_coverings_of_isPullback family.f hfamily base _ _
      (fun i ↦ (IsPullback.of_hasPullback _ _).flip)

end PreZeroHypercover

end CategoryTheory
