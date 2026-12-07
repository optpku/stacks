module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameGeometry

/-! Canonical Frobenius labels using mathlib's quotient conjugacy classes. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
noncomputable section
open ProfiniteGrp (hatZ hatZNatCast)
universe u v

namespace MultiplicativeGroupTame

/-- Compatibility name for the canonical mathlib conjugacy-class quotient. -/
abbrev ConjugacyOrbit (G : Type u) [Group G] := ConjClasses G

variable (k : Type u) [Field k] [Finite k] (η : GeometricPoint (space k))

/-- The set of local Frobenius elements transported along all paths to the base point. -/
def frobeniusOrbitCarrier (x : closedPoints (overField k).left) :
    Set (fundamentalGroup k η) :=
  {g | ∃ t : fiber k (pointOver k x) ≅ fiber k η, g = frobeniusAlong k η x t}

/-- Path existence for the connected tame Galois category makes this concrete set nonempty. -/
theorem frobeniusOrbitCarrier_nonempty (x : closedPoints (overField k).left) :
    (frobeniusOrbitCarrier k η x).Nonempty := by
  sorry

/-- Paths form a torsor under fiber automorphisms, so their images are exactly one conjugacy orbit. -/
theorem frobeniusOrbitCarrier_mem_iff (x : closedPoints (overField k).left)
    {g h : fundamentalGroup k η} (hg : g ∈ frobeniusOrbitCarrier k η x) :
    h ∈ frobeniusOrbitCarrier k η x ↔ IsConj g h := by
  sorry

/-- The path-defined carrier is the canonical carrier of every class in `frobeniusClass`. -/
theorem frobeniusOrbitCarrier_eq_carrier (x : closedPoints (overField k).left)
    {c : ConjClasses (fundamentalGroup k η)} (hc : c ∈ frobeniusClass k η x) :
    frobeniusOrbitCarrier k η x = ConjClasses.carrier c := by
  rcases hc with ⟨t, rfl⟩
  ext g
  constructor
  · rintro ⟨t', rfl⟩
    apply ConjClasses.mem_carrier_iff_mk_eq.2
    apply ConjClasses.mk_eq_mk_iff_isConj.2
    exact ((frobeniusOrbitCarrier_mem_iff k η x ⟨t, rfl⟩).1 ⟨t', rfl⟩).symm
  · intro hg
    have hmk : ConjClasses.mk g =
        ConjClasses.mk (frobeniusAlong k η x t) :=
      ConjClasses.mem_carrier_iff_mk_eq.1 hg
    have hconj : IsConj (frobeniusAlong k η x t) g :=
      ConjClasses.mk_eq_mk_iff_isConj.1 hmk.symm
    exact (frobeniusOrbitCarrier_mem_iff k η x ⟨t, rfl⟩).2 hconj

/-- Every representative of the actual degree-d orbit has numerical degree d. -/
theorem label_degree (p : ℕ) [Fact p.Prime] (ηp : GeometricPoint (space (ZMod p)))
    (d : ℕ+) (x : points (ZMod p) d) (g : fundamentalGroup (ZMod p) ηp)
    (hg : g ∈ frobeniusOrbitCarrier (ZMod p) ηp x.val) :
    degreeToIntegers p ηp g = hatZNatCast d.val := by
  obtain ⟨t, rfl⟩ := hg
  exact frobeniusAlong_degree p ηp d x t

end MultiplicativeGroupTame
