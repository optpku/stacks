module

public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.CycleGroup.Localization

/-!
# Localization of Chow groups at an open subscheme

This file defines the fixed-degree Chow-group maps associated to an open subscheme and its
reduced closed complement, packages them as a short complex, and states its exactness.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.CycleGroup.Localization

/-- A locally finite boundary family on a quasi-compact open immersion can be summed on
its ambient point closures using the existing boundary. The functions on those ambient
closures and their dimension conditions are explicit inputs. -/
theorem boundary_open_apply {X : Scheme.{u}} [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (U : X.Opens) [QuasiCompact U.ι]
    (k : ℤ) {J : Type v} (x : J → U.toScheme)
    (hx : ∀ j, d (U.ι (x j)) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (U.ι (x j))).functionFieldˣ)
    (hlocal : LocallyFinite fun j ↦
      (Scheme.PointClosure.closedSubset (x j) : Set U.toScheme)) (z : X) :
    CycleGroup.toAlgebraicCycle d k
      (RationalEquivalence.boundary d k (fun j ↦ U.ι (x j)) hx f
        (RationalEquivalence.locallyFinite_image_pointClosure U.ι x hlocal)) z =
      ∑ᶠ j, CycleGroup.toAlgebraicCycle d k
        (RationalEquivalence.principal d k (U.ι (x j)) (hx j) (f j)) z :=
  RationalEquivalence.boundary_image_apply d k U.ι x hx f hlocal z

/-- If two cycles restrict to rationally equivalent cycles on an open subscheme, their
difference is rationally equivalent to a cycle pushed forward from the reduced complement. -/
theorem exists_closedPushforward {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (U : X.Opens) (k : ℤ) (α β : CycleGroup X (p.relativeDimensionFunction δ) k)
    (h : @RationalEquivalence.RationallyEquivalent U.toScheme
      (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k
      (openPullback p δ U k α) (openPullback p δ U k β)) :
    ∃ γ : CycleGroup (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
        (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
        k,
      @RationalEquivalence.RationallyEquivalent X
        (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k α
        (β + closedPushforward p δ U k γ) := sorry

end AlgebraicGeometry.CycleGroup.Localization

namespace AlgebraicGeometry.ChowGroup.Localization

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]

/-- Open restriction carries rational boundaries to rational boundaries. -/
theorem openPullback_mem_boundaries (U : X.Opens) (k : ℤ) :
    @RationalEquivalence.boundaries X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k ≤
      (@RationalEquivalence.boundaries U.toScheme
        (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
        ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k).comap
        (CycleGroup.Localization.openPullback p δ U k) := sorry

/-- Pushforward from the reduced closed complement on degree-`k` Chow groups. -/
noncomputable def closedPushforward (U : X.Opens) (k : ℤ) :
    @ChowGroup (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
        (LocallyOfFiniteType.isLocallyNoetherian
          ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p))
        (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
        inferInstance k →+
      @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k :=
  @ChowGroup.map S inferInstance δ inferInstance
    (Over.mk ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)) (Over.mk p)
    (inferInstanceAs (LocallyOfFiniteType
      ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)))
    (inferInstanceAs (LocallyOfFiniteType p))
    (Over.homMk (Scheme.ClosedSubschemeStructure.reduced U.compl).ι rfl)
    (inferInstanceAs (IsProper (Scheme.ClosedSubschemeStructure.reduced U.compl).ι)) k

/-- Closed-complement pushforward on a Chow class is induced by cycle pushforward. -/
theorem closedPushforward_chowClass (U : X.Opens) (k : ℤ)
    (γ : CycleGroup (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
      (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
      k) :
    Localization.closedPushforward p δ U k
        (@chowClass (Scheme.ClosedSubschemeStructure.reduced U.compl).subscheme
          (LocallyOfFiniteType.isLocallyNoetherian
            ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p))
          (((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p).relativeDimensionFunction δ)
          inferInstance k γ) =
      @chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k
        (CycleGroup.Localization.closedPushforward p δ U k γ) := by
  rfl

/-- Restriction to an open subscheme on degree-`k` Chow groups. -/
noncomputable def openPullback (U : X.Opens) (k : ℤ) :
    @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k →+
      @ChowGroup U.toScheme (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
        ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k :=
  QuotientAddGroup.map
    (@RationalEquivalence.boundaries X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k)
    (@RationalEquivalence.boundaries U.toScheme
      (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k)
    (CycleGroup.Localization.openPullback p δ U k)
    (openPullback_mem_boundaries p δ U k)

/-- Open pullback on a Chow class is induced by coefficientwise cycle restriction. -/
theorem openPullback_chowClass (U : X.Opens) (k : ℤ)
    (α : CycleGroup X (p.relativeDimensionFunction δ) k) :
    Localization.openPullback p δ U k
        (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
          (p.relativeDimensionFunction δ) inferInstance k α) =
      @chowClass U.toScheme (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
        ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k
        (CycleGroup.Localization.openPullback p δ U k α) := by
  rfl

/-- Closed-complement pushforward followed by open pullback is zero on Chow groups. -/
theorem closedPushforward_comp_openPullback (U : X.Opens) (k : ℤ) :
    AddCommGrpCat.ofHom (Localization.closedPushforward p δ U k) ≫
      AddCommGrpCat.ofHom (Localization.openPullback p δ U k) = 0 := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  letI := LocallyOfFiniteType.isLocallyNoetherian
    ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)
  ext γ
  change Localization.openPullback p δ U k
    (Localization.closedPushforward p δ U k (chowClass _ k γ)) = 0
  rw [closedPushforward_chowClass, openPullback_chowClass]
  have hγ := ConcreteCategory.congr_hom
    (CycleGroup.Localization.closedPushforward_comp_openPullback p δ U k) γ
  change CycleGroup.Localization.openPullback p δ U k
    (CycleGroup.Localization.closedPushforward p δ U k γ) = 0 at hγ
  rw [hγ, map_zero]

/-- The localization short complex of degree-`k` Chow groups associated to an open subscheme. -/
noncomputable def complex (U : X.Opens) (k : ℤ) : ShortComplex Ab :=
  ShortComplex.mk (AddCommGrpCat.ofHom (Localization.closedPushforward p δ U k))
    (AddCommGrpCat.ofHom (Localization.openPullback p δ U k))
    (closedPushforward_comp_openPullback p δ U k)

/-- The first arrow in the Chow localization complex is closed-complement pushforward. -/
theorem complex_f (U : X.Opens) (k : ℤ) :
    (Localization.complex p δ U k).f =
      AddCommGrpCat.ofHom (Localization.closedPushforward p δ U k) := by
  rfl

/-- The second arrow in the Chow localization complex is open pullback. -/
theorem complex_g (U : X.Opens) (k : ℤ) :
    (Localization.complex p δ U k).g =
      AddCommGrpCat.ofHom (Localization.openPullback p δ U k) := by
  rfl

/-- The Chow localization complex is exact at the ambient scheme, and restriction to the open
subscheme is an epimorphism. -/
theorem exact {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
    (U : X.Opens) (k : ℤ) :
    (complex p δ U k).Exact ∧ Epi (complex p δ U k).g := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  letI := LocallyOfFiniteType.isLocallyNoetherian
    ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)
  constructor
  · show (complex p δ U k).Exact
    apply (ShortComplex.ab_exact_iff _).2
    intro α hα
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α
    change Localization.openPullback p δ U k (chowClass _ k α) = 0 at hα
    rw [openPullback_chowClass] at hα
    obtain ⟨γ, hγ⟩ := CycleGroup.Localization.exists_closedPushforward p δ U k α 0 (by
      simpa only [RationalEquivalence.RationallyEquivalent, map_zero, sub_zero] using
        (QuotientAddGroup.eq_zero_iff _).1 hα)
    refine ⟨chowClass _ k γ, ?_⟩
    change Localization.closedPushforward p δ U k (chowClass _ k γ) = chowClass _ k α
    rw [closedPushforward_chowClass]
    apply Eq.symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa only [RationalEquivalence.RationallyEquivalent, zero_add] using hγ
  · show Epi (complex p δ U k).g
    apply (AddCommGrpCat.epi_iff_surjective _).2
    intro α
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective α
    obtain ⟨β, hβ⟩ := CycleGroup.Localization.openPullback_surjective p δ U k α
    refine ⟨chowClass _ k β, ?_⟩
    change Localization.openPullback p δ U k (chowClass _ k β) = chowClass _ k α
    rw [openPullback_chowClass, hβ]

/-- Restriction to an open subscheme is canonically an epimorphism on Chow groups. -/
instance openPullback_epi (U : X.Opens) (k : ℤ) :
    Epi (Localization.complex p δ U k).g :=
  (Localization.exact p δ U k).2

/-- A map killing closed-complement classes kills the closure lift of every open boundary.
This is the well-definedness law for descent; it does not select a lift or an inverse. -/
theorem closureLift_boundary {M : Type*} [AddCommGroup M] (U : X.Opens) (k : ℤ)
    (φ : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k →+ M)
    (hφ : ∀ γ, φ (Localization.closedPushforward p δ U k γ) = 0) :
    @RationalEquivalence.boundaries U.toScheme
        (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
        ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k ≤
      (φ.comp ((@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k).comp
          (CycleGroup.Localization.closureLift p δ U k))).ker := by
  letI := LocallyOfFiniteType.isLocallyNoetherian p
  letI := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p)
  letI := LocallyOfFiniteType.isLocallyNoetherian
    ((Scheme.ClosedSubschemeStructure.reduced U.compl).ι ≫ p)
  intro α hα
  change φ (chowClass _ k (CycleGroup.Localization.closureLift p δ U k α)) = 0
  obtain ⟨γ, hγ⟩ := CycleGroup.Localization.exists_closedPushforward p δ U k
    (CycleGroup.Localization.closureLift p δ U k α) 0 (by
      change CycleGroup.Localization.openPullback p δ U k
        (CycleGroup.Localization.closureLift p δ U k α) -
          CycleGroup.Localization.openPullback p δ U k 0 ∈ _
      rw [CycleGroup.Localization.openPullback_closureLift, map_zero, sub_zero]
      exact hα)
  have hc : chowClass _ k (CycleGroup.Localization.closureLift p δ U k α) =
      Localization.closedPushforward p δ U k (chowClass _ k γ) := by
    rw [closedPushforward_chowClass]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa only [RationalEquivalence.RationallyEquivalent, zero_add] using hγ
  rw [hc]
  exact hφ _

/-- Descend by closing open cycle representatives and then taking their Chow classes.
Only the well-definedness proof uses localization; the value uses the displayed closure lift. -/
noncomputable def desc {M : Type*} [AddCommGroup M] (U : X.Opens) (k : ℤ)
    (φ : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k →+ M)
    (hφ : ∀ γ, φ (Localization.closedPushforward p δ U k γ) = 0) :
    @ChowGroup U.toScheme (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
      ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k →+ M :=
  QuotientAddGroup.lift _
    (φ.comp ((@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k).comp
        (CycleGroup.Localization.closureLift p δ U k)))
    (closureLift_boundary p δ U k φ hφ)

/-- The descended map computes on an open cycle by the specified ambient closure. -/
theorem desc_chowClass {M : Type*} [AddCommGroup M] (U : X.Opens) (k : ℤ)
    (φ : @ChowGroup X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance k →+ M)
    (hφ : ∀ γ, φ (Localization.closedPushforward p δ U k γ) = 0)
    (α : CycleGroup U.toScheme ((U.ι ≫ p).relativeDimensionFunction δ) k) :
    desc p δ U k φ hφ
      (@chowClass U.toScheme (LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ p))
        ((U.ι ≫ p).relativeDimensionFunction δ) inferInstance k α) =
      φ (@chowClass X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k
        (CycleGroup.Localization.closureLift p δ U k α)) := rfl

end AlgebraicGeometry.ChowGroup.Localization
