module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- Projective classes of nonzero endomorphisms of `V`. -/
abbrev Space (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] :=
  Projectivization k (Module.End k V)

/-- The symmetric-algebra map induced by an endomorphism preserves the grading by powers of
degree-one elements. -/
theorem gradedMap_mem (g : Module.End k V) {d : ℕ}
    {x : SymmetricAlgebra k V} (hx : x ∈ grading k V d) :
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι k V).comp g) x ∈ grading k V d := by
  change x ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ d at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simpa only [AlgHom.commutes] using degreeZero_mem (V := V) r
  | add x y i hx hy ihx ihy =>
    simpa only [map_add] using (grading k V i).add_mem ihx ihy
  | mem_mul v hv i x hx ih =>
    obtain ⟨v, rfl⟩ := hv
    rw [map_mul, SymmetricAlgebra.lift_ι_apply]
    simpa only [add_comm 1 i, LinearMap.comp_apply] using SetLike.mul_mem_graded
      (show SymmetricAlgebra.ι k V (g v) ∈ grading k V 1 by
        simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) (g v)) ih

/-- The graded symmetric-algebra map induced by an endomorphism. -/
def gradedMap (g : Module.End k V) : grading k V →+*ᵍ grading k V where
  toRingHom := SymmetricAlgebra.lift ((SymmetricAlgebra.ι k V).comp g)
  map_mem := gradedMap_mem g

/-- The chosen nonzero representative of a projective endomorphism class. -/
abbrev representative (g : Space k V) : Module.End k V :=
  g.rep

/-- The natural domain `U_g` of the rational projective map induced by `[g]`. -/
abbrev domain (g : Space k V) : (scheme k V).Opens :=
  projMapDomain (gradedMap (representative g))

/-- The rational projective map `r_g : U_g ⟶ ℙ(V)` induced by `[g]`. -/
def hom (g : Space k V) : (domain g).toScheme ⟶ scheme k V :=
  projMapMap (gradedMap (representative g))

/-- The representative used by the partial map differs from the supplied nonzero map by a
unit scalar. No representative is selected from an unproved existence statement. -/
theorem representative_mk (g : Module.End k V) (hg : g ≠ 0) :
    ∃ a : kˣ, a • g = representative (Projectivization.mk k g hg) :=
  Projectivization.exists_smul_eq_mk_rep k g hg

/-- Degree-one generators are sent to the actual images of vectors. -/
@[simp] theorem gradedMap_ι (g : Module.End k V) (v : V) :
    gradedMap g (SymmetricAlgebra.ι k V v) = SymmetricAlgebra.ι k V (g v) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- Degree-one images already cut out the entire domain of the symmetric-algebra map. -/
theorem gradedMap_domain_eq_iSup (g : Module.End k V) :
    projMapDomain (gradedMap g) = ⨆ v : V, vectorBasicOpen (g v) := by
  apply le_antisymm
  · refine iSup_le fun f ↦ ?_
    intro x hx
    by_contra h
    have hv (v : V) : SymmetricAlgebra.ι k V (g v) ∈ x.asHomogeneousIdeal.toIdeal := by
      by_contra hv
      exact h ((le_iSup (fun w : V ↦ vectorBasicOpen (g w)) v) hv)
    let I : Ideal (SymmetricAlgebra k V) :=
      x.asHomogeneousIdeal.toIdeal.comap (gradedMap g).toRingHom
    have hI : LinearMap.range (SymmetricAlgebra.ι k V) ≤ I.restrictScalars k := by
      rintro _ ⟨v, rfl⟩
      change gradedMap g (SymmetricAlgebra.ι k V v) ∈ x.asHomogeneousIdeal.toIdeal
      simpa only [gradedMap_ι] using hv v
    have hf := f.mem_degree
    change f.val ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ f.degree at hf
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt f.degree_pos)
    rw [hd, pow_succ'] at hf
    have hp : LinearMap.range (SymmetricAlgebra.ι k V) *
        LinearMap.range (SymmetricAlgebra.ι k V) ^ d ≤ I.restrictScalars k := by
      refine Submodule.mul_le.mpr ?_
      intro v hv y _
      exact I.mul_mem_right y (hI hv)
    exact hx (hp hf)
  · refine iSup_le fun v ↦ ?_
    simpa only [gradedMap_ι, vectorBasicOpen] using basicOpen_le_projMapDomain (gradedMap g)
      Nat.zero_lt_one (show SymmetricAlgebra.ι k V v ∈ grading k V 1 by
        simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)

/-- Rescaling a degree-one section by a unit preserves its standard open. -/
theorem vectorBasicOpen_unit_smul (a : kˣ) (v : V) :
    vectorBasicOpen (k := k) ((a : k) • v) = vectorBasicOpen (k := k) v := by
  ext x
  change SymmetricAlgebra.ι k V ((a : k) • v) ∉ x.asHomogeneousIdeal.toIdeal ↔ _
  rw [map_smul]
  exact not_congr ((x.asHomogeneousIdeal.toIdeal.restrictScalars k).smul_mem_iff
    (Units.ne_zero a))

/-- Unit rescaling does not change the natural open domain. -/
theorem domain_smul (g : Module.End k V) (a : kˣ) :
    projMapDomain (gradedMap (a • g)) = projMapDomain (gradedMap g) := by
  rw [gradedMap_domain_eq_iSup, gradedMap_domain_eq_iSup]
  congr 1
  funext v
  exact vectorBasicOpen_unit_smul a (g v)

/-- The projective domain is the union of the nonvanishing degree-one sections `g(v)`. -/
theorem domain_eq_iSup (g : Space k V) :
    domain g = ⨆ v : V, vectorBasicOpen (representative g v) :=
  gradedMap_domain_eq_iSup (representative g)

/-- The domain stored for `[g]` is the domain of the original endomorphism. -/
theorem domain_mk (g : Module.End k V) (hg : g ≠ 0) :
    domain (Projectivization.mk k g hg) = projMapDomain (gradedMap g) := by
  obtain ⟨a, ha⟩ := representative_mk g hg
  change projMapDomain (gradedMap (representative (Projectivization.mk k g hg))) = _
  rw [← ha]
  exact domain_smul g a

/-- The stored partial map for `[g]` is the one induced by `g`, with the canonical open
comparison. This is a scheme-level statement, not merely a statement about rational points. -/
theorem hom_mk (g : Module.End k V) (hg : g ≠ 0) :
    hom (Projectivization.mk k g hg) =
      ((scheme k V).isoOfEq (domain_mk g hg)).hom ≫
        projMapMap (gradedMap g) := sorry

/-- The partial projective map acts on degree-one standard opens by `v ↦ g(v)`. -/
theorem hom_preimage_vectorBasicOpen (g : Space k V) (v : V) :
    (domain g).ι ''ᵁ (hom g ⁻¹ᵁ vectorBasicOpen v) =
      vectorBasicOpen (representative g v) := by
  simpa only [domain, hom, vectorBasicOpen, gradedMap_ι] using
    projMapMap_preimage_basicOpen (gradedMap (representative g)) Nat.zero_lt_one
      (show SymmetricAlgebra.ι k V v ∈ grading k V 1 by
        simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)

/-- The standard-open computation at every scheme point of the natural domain. -/
theorem hom_mem_vectorBasicOpen (g : Space k V) (x : domain g) (v : V) :
    hom g x ∈ vectorBasicOpen v ↔ (x : scheme k V) ∈ vectorBasicOpen (representative g v) := by
  constructor
  · intro hx
    have hx' : (x : scheme k V) ∈ (domain g).ι ''ᵁ (hom g ⁻¹ᵁ vectorBasicOpen v) :=
      ⟨x, hx, rfl⟩
    rwa [hom_preimage_vectorBasicOpen] at hx'
  · intro hx
    rw [← hom_preimage_vectorBasicOpen] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyx' : y = x := Subtype.ext hyx
    subst y
    exact hy

/-- The standard-open computation is independent of the representative stored for `[g]`. -/
theorem hom_mk_mem_vectorBasicOpen (g : Module.End k V) (hg : g ≠ 0)
    (x : domain (Projectivization.mk k g hg)) (v : V) :
    hom (Projectivization.mk k g hg) x ∈ vectorBasicOpen v ↔
      (x : scheme k V) ∈ vectorBasicOpen (g v) := by
  rw [hom_mem_vectorBasicOpen]
  obtain ⟨a, ha⟩ := representative_mk g hg
  rw [← ha]
  change (x : scheme k V) ∈ vectorBasicOpen ((a : k) • g v) ↔ _
  rw [vectorBasicOpen_unit_smul]

/-- The closed image of a subset of `ℙ(V)` under the rational projective map induced by `[g]`. -/
def image (g : Space k V) (X : Set (scheme k V)) :
    TopologicalSpace.Closeds (scheme k V) :=
  TopologicalSpace.Closeds.closure
    ((hom g).base '' ((domain g).ι.base ⁻¹' X))

/-- The projective class `[id_V]`. -/
def identity [Nontrivial V] : Space k V :=
  Projectivization.mk k (1 : Module.End k V) one_ne_zero

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism
