module

public import ReasLib.RepresentationTheory.Continuous.CompactRegular.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Full support and faithful L² translation

The continuous-to-L² map is injective for every finite measure positive on
nonempty open sets. Haar measures have this property. Right translation below
is the canonical pullback on `Lp`, so its formula agrees with `translate` on
continuous functions. No normalization of the Haar measure is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CompactAddGroupRegular

/-- Full support prevents distinct continuous functions from becoming equal in L². -/
theorem continuousToL2_injective {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Function.Injective (ContinuousMap.toLp (E := ℂ) 2 μ ℂ :
      C(X, ℂ) → Lp ℂ 2 μ) :=
  ContinuousMap.toLp_injective μ

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsAddHaarMeasure]

/-- Right translation on L², constructed by measure-preserving pullback. -/
def l2Translate (g : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x ↦ x + g) (measurePreserving_add_right μ g)

/-- The translation formula holds almost everywhere, as required for L² vectors. -/
theorem l2Translate_coeFn (g : G) (v : Lp ℂ 2 μ) :
    l2Translate μ g v =ᵐ[μ] fun x ↦ v (x + g) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_add_right μ g)

/-- The continuous-function inclusion intertwines the two canonical translations. -/
theorem l2Translate_toLp (g : G) (f : C(G, ℂ)) :
    l2Translate μ g (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ (translate g f) := by
  apply Lp.ext
  exact (l2Translate_coeFn μ g _).trans
    (((measurePreserving_add_right μ g).quasiMeasurePreserving.ae_eq
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (translate g f)).symm)

/-- Haar full support makes the continuous-function inclusion injective. -/
theorem haarToL2_injective :
    Function.Injective (ContinuousMap.toLp (E := ℂ) 2 μ ℂ :
      C(G, ℂ) → Lp ℂ 2 μ) :=
  continuousToL2_injective μ

/-- A separating continuous function supplies an actual nonfixed L² vector. -/
theorem exists_l2Translate_ne [T2Space G] {g : G} (hg : g ≠ 0) :
    ∃ v : Lp ℂ 2 μ, l2Translate μ g v ≠ v := by
  obtain ⟨f, hf⟩ := exists_translate_ne hg
  refine ⟨ContinuousMap.toLp 2 μ ℂ f, ?_⟩
  rw [l2Translate_toLp]
  exact fun h ↦ hf (haarToL2_injective μ h)

/-- An element acting trivially on all L² vectors is zero. -/
theorem eq_zero_of_l2Translate_eq [T2Space G] {g : G}
    (hg : ∀ v : Lp ℂ 2 μ, l2Translate μ g v = v) : g = 0 := by
  by_contra h
  obtain ⟨v, hv⟩ := exists_l2Translate_ne μ h
  exact hv (hg v)

end CompactAddGroupRegular
