module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.EssentialFiniteness.RingHom

/-!
# Essentially smooth algebras

This leaf owns the localization-of-a-smooth-algebra formulation of essential
smoothness and its basic introduction interfaces.
-/

@[expose] public section

universe u v w

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- The essentially smooth algebra predicate used in Lemma 23.10.1 (0FCW): formal smoothness
together with essential finite presentation.  The equivalent localization-of-a-smooth-algebra
presentation is exposed by `Algebra.essSmooth_iff_exists_smooth`. -/
@[stacks 0FCW "essentially smooth algebra predicate"]
class EssSmooth : Prop where
  /-- An essentially smooth algebra is formally smooth. -/
  formallySmooth : FormallySmooth R S
  /-- An essentially smooth algebra is essentially finitely presented. -/
  essFinitePresentation : EssFinitePresentation R S

/-- Essential smoothness is equivalent to formal smoothness and essential finite presentation. -/
theorem essSmooth_iff_formallySmooth_and_essFinitePresentation :
    EssSmooth R S ↔ FormallySmooth R S ∧ EssFinitePresentation R S :=
  ⟨fun h ↦ ⟨h.formallySmooth, h.essFinitePresentation⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The source-facing localization presentation of an essentially smooth algebra. -/
theorem essSmooth_iff_exists_smooth :
    EssSmooth R S ↔
      ∃ (P : Type (max u v)) (_ : CommRing P) (_ : Algebra R P) (_ : Algebra P S)
        (_ : IsScalarTower R P S) (M : Submonoid P), Smooth R P ∧ IsLocalization M S := sorry

/-- A localization of a smooth `R`-algebra is essentially smooth over `R`. -/
theorem EssSmooth.of_isLocalization
    (P : Type w) [CommRing P] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [Smooth R P] (M : Submonoid P) [IsLocalization M S] :
    EssSmooth R S := by
  haveI : FormallySmooth P S := FormallySmooth.of_isLocalization M
  refine ⟨FormallySmooth.comp R P S, ?_⟩
  exact EssFinitePresentation.of_isLocalization R S P M

/-- A smooth `R`-algebra is essentially smooth over `R`. -/
theorem EssSmooth.of_smooth [Smooth R S] :
    EssSmooth R S := by
  haveI : IsLocalization (⊥ : Submonoid S) S := IsLocalization.self bot_le
  exact EssSmooth.of_isLocalization R S S ⊥

attribute [instance] EssSmooth.of_smooth

/-- A formally smooth, essentially finitely presented algebra is essentially smooth. -/
theorem EssSmooth.of_formallySmooth_of_essFinitePresentation
    (hformal : FormallySmooth R S) (hfinite : EssFinitePresentation R S) :
    EssSmooth R S := ⟨hformal, hfinite⟩

/-- An essentially smooth algebra is flat. -/
theorem EssSmooth.flat [EssSmooth R S] : Module.Flat R S := by
  obtain ⟨P, _, _, _, _, M, hP, hM⟩ := (essSmooth_iff_exists_smooth R S).mp inferInstance
  letI := hP
  letI := hM
  haveI : Module.Flat P S := IsLocalization.flat S M
  exact Module.Flat.trans R P S

attribute [instance] EssSmooth.formallySmooth EssSmooth.essFinitePresentation EssSmooth.flat

end Algebra

namespace RingHom

/-- The map-first essentially smooth predicate used in Lemma 23.10.1 (0FCW), formed using the
algebra structure induced by the map itself. -/
@[algebraize RingHom.EssSmooth.toAlgebra,
  stacks 0FCW "essentially smooth ring-map predicate"]
def EssSmooth {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : Prop :=
  @Algebra.EssSmooth R S _ _ f.toAlgebra

/-- The map-first essentially smooth predicate agrees with the algebra predicate on an ambient
algebra map. -/
theorem essSmooth_algebraMap
    (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S] :
    (algebraMap R S).EssSmooth ↔ Algebra.EssSmooth R S := by
  rw [EssSmooth, toAlgebra_algebraMap]

/-- A ring homomorphism is essentially smooth exactly when it is formally smooth and essentially
finitely presented. -/
@[stacks 0FCW "map-first definition of essential smoothness"]
theorem essSmooth_def
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    f.EssSmooth ↔ f.FormallySmooth ∧ f.EssFinitePresentation := by
  letI := f.toAlgebra
  exact Algebra.essSmooth_iff_formallySmooth_and_essFinitePresentation R S

/-- A ring homomorphism is essentially smooth exactly when it factors as a smooth map followed by
a localization map. -/
@[stacks 0FCW "map-first smooth-localization presentation"]
theorem essSmooth_iff_exists_smooth
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    f.EssSmooth ↔
      ∃ (P : Type (max u v)) (_ : CommRing P) (g : R →+* P),
        g.Smooth ∧ ∃ (M : Submonoid P) (h : P →+* S),
          M.IsLocalizationMap h ∧ f = h.comp g := by
  constructor
  · intro hf
    letI := f.toAlgebra
    obtain ⟨P, _, _, _, _, M, hP, hM⟩ :=
      (Algebra.essSmooth_iff_exists_smooth R S).mp hf
    let g : R →+* P := algebraMap R P
    let h : P →+* S := algebraMap P S
    refine ⟨P, inferInstance, g, ?_, M, h, ?_, ?_⟩
    · rw [RingHom.smooth_algebraMap]
      exact hP
    · exact (isLocalization_iff_isLocalizationMap M S).mp hM
    · apply RingHom.ext
      intro x
      change f x = ((algebraMap P S).comp (algebraMap R P)) x
      rw [← IsScalarTower.algebraMap_eq R P S]
      simp [RingHom.algebraMap_toAlgebra]
  · rintro ⟨P, _, g, hg, M, h, hM, rfl⟩
    letI := g.toAlgebra
    letI := hg.toAlgebra
    letI := h.toAlgebra
    letI := (h.comp g).toAlgebra
    haveI : IsScalarTower R P S :=
      IsScalarTower.of_algebraMap_eq' (by
        ext x
        simp [RingHom.algebraMap_toAlgebra])
    haveI : IsLocalization M S :=
      (isLocalization_iff_isLocalizationMap M S).mpr hM
    change @Algebra.EssSmooth R S _ _ (h.comp g).toAlgebra
    exact Algebra.EssSmooth.of_isLocalization R S P M

namespace EssSmooth

variable {R : Type u} {S : Type v} {T : Type*}
variable [CommRing R] [CommRing S] [CommRing T]

/-- The algebra structure canonically induced by an essentially smooth ring map is essentially
smooth. -/
theorem toAlgebra {f : R →+* S} (hf : f.EssSmooth) :
    @Algebra.EssSmooth R S _ _ f.toAlgebra := hf

/-- A smooth ring homomorphism is essentially smooth. -/
theorem of_smooth {f : R →+* S} (hf : f.Smooth) : f.EssSmooth := by
  letI := f.toAlgebra
  letI := hf.toAlgebra
  exact Algebra.EssSmooth.of_smooth R S

/-- A localization ring homomorphism is essentially smooth. -/
theorem of_isLocalization (f : R →+* S) (M : Submonoid R)
    (hf : M.IsLocalizationMap f) :
    f.EssSmooth := by
  letI := f.toAlgebra
  haveI : IsLocalization M S := (isLocalization_iff_isLocalizationMap M S).mpr hf
  exact Algebra.EssSmooth.of_isLocalization R S R M

/-- An essentially smooth ring homomorphism is formally smooth. -/
theorem formallySmooth {f : R →+* S} (hf : f.EssSmooth) : f.FormallySmooth :=
  (essSmooth_def _).mp hf |>.1

/-- An essentially smooth ring homomorphism is essentially finitely presented. -/
theorem essFinitePresentation {f : R →+* S} (hf : f.EssSmooth) :
    f.EssFinitePresentation := (essSmooth_def _).mp hf |>.2

/-- An essentially smooth ring homomorphism is flat. -/
theorem flat {f : R →+* S} (hf : f.EssSmooth) : f.Flat := by
  letI := f.toAlgebra
  letI := hf.toAlgebra
  exact Algebra.EssSmooth.flat R S

/-- Composition of essentially smooth ring homomorphisms is essentially smooth. -/
theorem comp {f : R →+* S} {g : S →+* T} (hf : f.EssSmooth) (hg : g.EssSmooth) :
    (g.comp f).EssSmooth :=
  (essSmooth_def _).mpr
    ⟨hf.formallySmooth.comp hg.formallySmooth,
      hf.essFinitePresentation.comp hg.essFinitePresentation⟩

/-- Localization-away maps are essentially smooth. -/
theorem holdsForLocalizationAway :
    RingHom.HoldsForLocalizationAway RingHom.EssSmooth := by
  intro R S _ _ _ r _
  exact of_isLocalization (algebraMap R S) (Submonoid.powers r)
    ((isLocalization_iff_isLocalizationMap _ _).mp inferInstance)

/-- The identity of a commutative ring is essentially smooth. -/
theorem id (R : Type u) [CommRing R] : (RingHom.id R).EssSmooth :=
  of_smooth (RingHom.Smooth.id R)

/-- Essential smoothness is stable under composition of ring homomorphisms. -/
theorem stableUnderComposition : RingHom.StableUnderComposition RingHom.EssSmooth :=
  fun _ _ _ _ _ _ _ _ hf hg ↦ hf.comp hg

/-- Essential smoothness is stable under base change. -/
theorem isStableUnderBaseChange : RingHom.IsStableUnderBaseChange RingHom.EssSmooth := by
  refine .mk (stableUnderComposition.respectsIso ?_) ?_
  · intro R S _ _ e
    exact of_smooth (RingHom.Smooth.of_bijective e.bijective)
  · introv hf
    rw [essSmooth_algebraMap] at hf ⊢
    letI := hf
    exact ⟨inferInstance, inferInstance⟩

/-- Essential smoothness is invariant under isomorphisms of ring maps. -/
theorem respectsIso : RingHom.RespectsIso RingHom.EssSmooth := by
  refine stableUnderComposition.respectsIso ?_
  intro R S _ _ e
  exact of_smooth (RingHom.Smooth.of_bijective e.bijective)

end EssSmooth

end RingHom
