module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HodgeCechComparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Zero
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Logarithmic Hodge generators on standard projective space

Local coordinate formulas and coefficient sheaves are owned by `HodgeChern.Local`.
The coefficient comparison is imported through `HodgeCechComparison`, so it can use those
formulas without depending on this final cohomology interface.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open SheafOfModules.RingedSite.ExteriorPower
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The named Chern power in ordinary Hodge cohomology: the canonical comparison applied
to the assembled logarithmic Čech class, with the total cup-product sign. -/
def hodgeChernPowerClass (A : Type u) [CommRing A] (n p : ℕ) :
    hodgeCohomology A n p :=
  hodgeChernClass A n p

/-- The named power is represented by the signed, assembled logarithmic cocycle, using
the specified Čech-to-ordinary comparison rather than a rank-one basis choice. -/
theorem hodgeChernPower_cocycle_spec (A : Type u) [CommRing A] (n p : ℕ) :
    hodgeChernPowerClass A n p = hodgeChernCechComparison A n p
      (((-1 : ℤ) ^ (p * (p - 1) / 2)) •
        (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
          (hodgeChernForm A n p)).homologyπ p (hodgeChernCycle A n p)) := rfl

/-- In degree zero the comparison sends the class of the restricted global unit to the
named Chern power; the total cup sign is one. See `hodgeChernCochain_zero_component`. -/
theorem hodgeChernPowerClass_zero (A : Type u) [CommRing A] (n : ℕ) :
    hodgeChernPowerClass A n 0 =
      hodgeChernCechComparison A n 0 (hodgeChernCechClass A n 0) := by
  simp [hodgeChernPowerClass, hodgeChernClass]

/-- In degree one there is no sign change: this is the comparison image of the Čech
class of `dlog(T_j/T_i)`. -/
theorem hodgeChernPowerClass_one (A : Type u) [CommRing A] (n : ℕ) :
    hodgeChernPowerClass A n 1 =
      hodgeChernCechComparison A n 1 (hodgeChernCechClass A n 1) := by
  simp [hodgeChernPowerClass, hodgeChernClass]

/-- The degree-one local representative is the logarithmic differential of the coordinate
transition unit, transported by the specified exterior-form comparison. -/
theorem hodgeChernPower_one_component (A : Type u) [CommRing A] (n : ℕ)
    (I : Fin 2 → Fin (n + 1)) :
    hodgeChernPowerExterior A n 1 I =
      (hodgeChernCoefficientIso A n 1).hom.hom.app (op (hodgeChernSupport A n 1 I))
        (Scheme.DeRham.logarithmicGenerator (toSpec A n) 1
          (hodgeChernSupport A n 1 I) (hodgeChernTransition A n 1 (by decide) I)) := by
  simp [hodgeChernPowerExterior, hodgeChernPower]

/-- The total cup of the signed degree-`p` and degree-`q` representatives is a cycle
whose image under the specified comparison is the named degree-`p+q` Chern power.
This statement uses the actual Čech cup and does not select cohomology representatives. -/
theorem hodgeChernPower_cup_spec (A : Type u) [CommRing A] (n p q : ℕ) :
    ∃ z : (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
        (hodgeChernForm A n (p + q))).cycles (p + q),
      (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
          (hodgeChernForm A n (p + q))).iCycles (p + q) z =
        (TopCat.Presheaf.Cech.termIso (hodgeChernComparisonCover A n)
          (hodgeChernAdditiveForm A n (p + q)).1 (p + q)).inv
          (hodgeChernCochainCup A n p q
            (((-1 : ℤ) ^ (p * (p - 1) / 2)) • hodgeChernCochainCoordinates A n p)
            (((-1 : ℤ) ^ (q * (q - 1) / 2)) • hodgeChernCochainCoordinates A n q)) ∧
      hodgeChernPowerClass A n (p + q) = hodgeChernCechComparison A n (p + q)
        ((RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
          (hodgeChernForm A n (p + q))).homologyπ (p + q) z) := by
  refine ⟨((-1 : ℤ) ^ ((p + q) * (p + q - 1) / 2)) •
    hodgeChernCycle A n (p + q), ?_, ?_⟩
  · rw [← hodgeChernPower_cup_compatibility]
    simp only [map_zsmul, hodgeChernCycle_iCycles, hodgeChernCochain] <;> rfl
  · simpa only [map_zsmul] using hodgeChernPower_cocycle_spec A n (p + q)

/-- Degree-zero Hodge cohomology of standard projective space, forgotten to additive groups,
is isomorphic to degree-zero cohomology of the degree-zero relative de Rham additive term
on the whole space. -/
theorem hodgeCohomology_zero_isIsomorphic_additiveTermH (A : Type u) [CommRing A] (n : ℕ) :
    IsIsomorphic
      ((forget₂ (ModuleCat A) AddCommGrpCat).obj (hodgeCohomology A n 0))
      ((Scheme.DeRham.additiveTerm (toSpec A n) 0).H' 0 (⊤ : (scheme A n).Opens)) := sorry

/-- For `1 ≤ n` and `p ≤ n`, the rank-one module `H^p(ℙⁿ_A, Ω^p)` admits a
`Fin 1` basis whose vector is the named Hodge Chern power. -/
theorem hodgeChernPower_basis (A : Type u) [CommRing A] (n : ℕ) (hn : 1 ≤ n)
    (p : ℕ) (hp : p ≤ n) :
    ∃ b : Module.Basis (Fin 1) A (hodgeCohomology A n p),
      b 0 = hodgeChernPowerClass A n p := sorry

end AlgebraicGeometry.ProjectiveSpace
