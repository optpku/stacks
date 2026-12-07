module

public import ReasLib.RingTheory.DividedPowers.Polynomial.Canonical

@[expose] public section

/-!
# Lifts and functoriality of divided-power polynomial algebras

The universal lift is constructed explicitly from a base divided-power morphism and ideal-valued
variables.  Its bundled form gives functoriality in the coefficient divided-power ring.
-/

noncomputable section

open DividedPowers

universe u v w x

namespace DPPolynomial

section Lift

variable {A : Type u} [CommSemiring A] {ι : Type v}
variable {I : Ideal A} {γ : DividedPowers I}
variable {C : Type w} [CommSemiring C] {K : Ideal C} {ε : DividedPowers K}

/-- The explicit ring homomorphism from divided-power polynomials determined by a base divided
power morphism and target-ideal values for the variables. -/
@[stacks 07H5 "lift from a divided-power polynomial algebra"]
noncomputable def lift (f : DPMorphism γ ε) (x : ι → K) : DPPolynomial A ι →+* C :=
  -- Local instance justification (instance diamond): `DividedPowerAlgebra.lift` is stated using
  -- `[Algebra A C]`, and the supplied morphism `f` uniquely determines this scoped structure.
  letI : Algebra A C := f.toRingHom.toAlgebra
  (DividedPowerAlgebra.lift ε
    ((K.subtype.restrictScalars A).comp (Finsupp.linearCombination A x))
    (fun m ↦ ((Finsupp.linearCombination A x) m).property)).toRingHom

/-- The explicit lift restricts to the prescribed divided-power morphism on the base ring. -/
@[simp]
theorem lift_comp_algebraMap (f : DPMorphism γ ε) (x : ι → K) :
    (lift f x).comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom := sorry

/-- The explicit lift sends each variable to its prescribed target-ideal value. -/
@[simp]
theorem lift_X (f : DPMorphism γ ε) (x : ι → K) (i : ι) :
    lift f x (X A i) = x i := sorry

/-- The explicit lift sends a formal divided power of a variable to the corresponding target
divided power. -/
@[simp]
theorem lift_dp (f : DPMorphism γ ε) (x : ι → K) (n : ℕ) (i : ι) :
    lift f x (dp A n i) = ε.dpow n (x i) := sorry

/-- The explicit lift sends the formal divided power of a finitely supported linear combination
to the corresponding target divided power. -/
@[simp]
theorem lift_apply_dp (f : DPMorphism γ ε) (x : ι → K) (n : ℕ) (m : ι →₀ A) :
    lift f x (DividedPowerAlgebra.dp A n m) =
      ε.dpow n (m.sum fun i a ↦ f a * x i) := sorry

/-- A divided-power polynomial lift preserves divided powers, restricts to the prescribed
base map, and sends every variable to its prescribed value. -/
structure IsLift (δ : DividedPowers (ideal A ι I))
    (f : DPMorphism γ ε) (x : ι → K) (φ : DPPolynomial A ι →+* C) : Prop where
  /-- The ring homomorphism preserves the chosen divided-power structures. -/
  isDPMorphism : IsDPMorphism δ ε φ
  /-- The ring homomorphism restricts to the prescribed base map. -/
  comp_algebraMap : φ.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom
  /-- The ring homomorphism takes every variable to its prescribed value. -/
  apply_X (i : ι) : φ (X A i) = x i

/-- The lift predicate is the conjunction of divided-power compatibility, base compatibility,
and the prescribed values on variables. -/
theorem isLift_iff {δ : DividedPowers (ideal A ι I)}
    {f : DPMorphism γ ε} {x : ι → K} {φ : DPPolynomial A ι →+* C} :
    IsLift δ f x φ ↔
      IsDPMorphism δ ε φ ∧
        φ.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom ∧
        ∀ i : ι, φ (X A i) = x i := sorry

/-- Under the canonical source divided powers, the explicit lift is a divided-power morphism. -/
theorem lift_isDPMorphism {δ : DividedPowers (ideal A ι I)} (hδ : IsCanonical γ δ)
    (f : DPMorphism γ ε) (x : ι → K) : IsDPMorphism δ ε (lift f x) := sorry

/-- The explicit lift satisfies the complete lift specification. -/
theorem lift_isLift {δ : DividedPowers (ideal A ι I)} (hδ : IsCanonical γ δ)
    (f : DPMorphism γ ε) (x : ι → K) : IsLift δ f x (lift f x) := sorry

/-- The explicit lift satisfies the complete specification whenever the source structure is
canonical. -/
def IsLift.ofCanonical {δ : DividedPowers (ideal A ι I)} (hδ : IsCanonical γ δ)
    (f : DPMorphism γ ε) (x : ι → K) : IsLift δ f x (lift f x) :=
  { isDPMorphism := lift_isDPMorphism hδ f x
    comp_algebraMap := lift_comp_algebraMap f x
    apply_X := lift_X f x }

/-- A divided-power polynomial lift from canonical source divided powers with the prescribed
base map and variable values equals the explicit lift. -/
theorem eq_lift {δ : DividedPowers (ideal A ι I)} {f : DPMorphism γ ε} {x : ι → K}
    {φ : DPPolynomial A ι →+* C} (hδ : IsCanonical γ δ) (hφ : IsLift δ f x φ) :
    φ = lift f x := sorry

/-- Package the explicit lift against any source structure satisfying `IsCanonical`.  This is the
low-level bridge used to compare the canonical owner with an externally supplied structure. -/
noncomputable def IsCanonical.dpLift {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) : DPMorphism δ ε :=
  DPMorphism.mk' (lift_isDPMorphism hδ f x)

/-- The underlying ring homomorphism of the low-level bundled lift is the explicit lift. -/
@[simp]
theorem IsCanonical.dpLift_toRingHom {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) :
    (hδ.dpLift f x).toRingHom = lift f x := sorry

/-- The low-level bundled lift sends each variable to its prescribed target-ideal value. -/
@[simp]
theorem IsCanonical.dpLift_X {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) (i : ι) :
    hδ.dpLift f x (X A i) = x i := sorry

/-- The low-level bundled lift sends every formal divided power of a variable to the
corresponding target divided power. -/
@[simp]
theorem IsCanonical.dpLift_dp {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) (n : ℕ) (i : ι) :
    hδ.dpLift f x (dp A n i) = ε.dpow n (x i) := sorry

/-- The low-level bundled lift computes divided powers of arbitrary finitely supported linear
combinations by the target divided-power operation. -/
@[simp]
theorem IsCanonical.dpLift_apply_dp {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) (n : ℕ)
    (m : ι →₀ A) :
    hδ.dpLift f x (DividedPowerAlgebra.dp A n m) =
      ε.dpow n (m.sum fun i a ↦ f a * x i) := sorry

/-- A low-level bundled lift is determined by its base map and variable values. -/
theorem IsCanonical.dpLift_unique {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) {φ : DPMorphism δ ε}
    (hbase : φ.toRingHom.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom)
    (hX : ∀ i : ι, φ (X A i) = x i) : φ = hδ.dpLift f x := sorry

/-- The low-level bundled lift is uniquely characterized by its base map and variable values. -/
theorem IsCanonical.existsUnique_dpLift {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) :
    ∃! φ : DPMorphism δ ε,
      φ.toRingHom.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom ∧
        ∀ i : ι, φ (X A i) = x i := sorry

/-- Against any canonical source structure, the explicit lift is the unique ring homomorphism
satisfying the divided-power, base, and variable specifications. -/
theorem IsCanonical.existsUnique_lift {δ : DividedPowers (ideal A ι I)}
    (hδ : IsCanonical γ δ) (f : DPMorphism γ ε) (x : ι → K) :
    ∃! φ : DPPolynomial A ι →+* C, IsLift δ f x φ := sorry

/-- The canonical bundled divided-power polynomial lift.  Its source structure is inferred
from the base divided powers, so callers need not supply a separate `δ` or a canonicity proof. -/
@[stacks 07H5 "canonical divided-power polynomial lift"]
noncomputable def dpLift (f : DPMorphism γ ε) (x : ι → K) :
    DPMorphism (dividedPowers (ι := ι) γ) ε :=
  (dividedPowers_isCanonical (ι := ι) γ).dpLift f x

/-- The underlying ring homomorphism of the canonical bundled lift is the explicit lift. -/
@[simp]
theorem dpLift_toRingHom (f : DPMorphism γ ε) (x : ι → K) :
    (dpLift f x).toRingHom = lift f x := sorry

/-- The canonical bundled lift sends each variable to its prescribed value. -/
@[simp]
theorem dpLift_X (f : DPMorphism γ ε) (x : ι → K) (i : ι) :
    dpLift f x (X A i) = x i := sorry

/-- The canonical bundled lift sends formal divided powers of variables to target divided
powers. -/
@[simp]
theorem dpLift_dp (f : DPMorphism γ ε) (x : ι → K) (n : ℕ) (i : ι) :
    dpLift f x (dp A n i) = ε.dpow n (x i) := sorry

/-- The canonical bundled lift computes formal divided powers of arbitrary finitely supported
linear combinations in the target divided-power structure. -/
@[simp]
theorem dpLift_apply_dp (f : DPMorphism γ ε) (x : ι → K) (n : ℕ) (m : ι →₀ A) :
    dpLift f x (DividedPowerAlgebra.dp A n m) =
      ε.dpow n (m.sum fun i a ↦ f a * x i) := sorry

/-- The canonical bundled lift is determined by its base map and variable values. -/
theorem dpLift_unique (f : DPMorphism γ ε) (x : ι → K)
    {φ : DPMorphism (dividedPowers γ) ε}
    (hbase : φ.toRingHom.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom)
    (hX : ∀ i : ι, φ (X A i) = x i) : φ = dpLift f x := sorry

/-- The canonical bundled divided-power polynomial lift is uniquely characterized by its base
map and variable values. -/
theorem existsUnique_dpLift (f : DPMorphism γ ε) (x : ι → K) :
    ∃! φ : DPMorphism (dividedPowers γ) ε,
      φ.toRingHom.comp (algebraMap A (DPPolynomial A ι)) = f.toRingHom ∧
        ∀ i : ι, φ (X A i) = x i := sorry

/-- The explicit lift is the unique ring homomorphism satisfying the canonical divided-power,
base, and variable specifications. -/
@[stacks 07H5 "universal property of indexed divided-power polynomials"]
theorem existsUnique_lift (f : DPMorphism γ ε) (x : ι → K) :
    ∃! φ : DPPolynomial A ι →+* C, IsLift (dividedPowers γ) f x φ := sorry

end Lift

section Map

variable {A : Type u} [CommSemiring A] {I : Ideal A} {γ : DividedPowers I}
variable {B : Type w} [CommSemiring B] {J : Ideal B} {δ : DividedPowers J}
variable {ι : Type v}

/-- Map coefficients of divided-power polynomials along a divided-power morphism, fixing the
variable indices.  This is the canonical map obtained from the universal `dpLift`. -/
@[stacks 07H5 "functoriality in the divided-power coefficient ring"]
noncomputable def map (f : DPMorphism γ δ) :
    DPMorphism (dividedPowers (ι := ι) γ) (dividedPowers (ι := ι) δ) :=
  dpLift ((algebraMapDP (ι := ι) δ).comp f)
    (fun i ↦ ⟨X B i, X_mem_ideal B ι J i⟩)

/-- The coefficient map restricts on the base ring to the supplied divided-power morphism,
followed by the target algebra map. -/
@[simp]
theorem map_comp_algebraMap (f : DPMorphism γ δ) :
    (map (ι := ι) f).toRingHom.comp (algebraMap A (DPPolynomial A ι)) =
      (algebraMap B (DPPolynomial B ι)).comp f.toRingHom := sorry

/-- Mapping coefficients fixes every variable. -/
@[simp]
theorem map_X (f : DPMorphism γ δ) (i : ι) :
    map f (X A i) = X B i := sorry

/-- Mapping coefficients fixes the index and degree of every formal divided power of a
variable. -/
@[simp]
theorem map_dp (f : DPMorphism γ δ) (n : ℕ) (i : ι) :
    map f (dp A n i) = dp B n i := sorry

/-- Mapping coefficients evaluates a formal divided power through the canonical target
divided-power operation. -/
@[simp]
theorem map_apply_dp (f : DPMorphism γ δ) (n : ℕ) (m : ι →₀ A) :
    map f (DividedPowerAlgebra.dp A n m) =
      (dividedPowers δ).dpow n
        (m.sum fun i a ↦ algebraMap B (DPPolynomial B ι) (f a) * X B i) := sorry

/-- Mapping coefficients along the identity divided-power morphism is the identity. -/
@[simp]
theorem map_id :
    map (ι := ι) (DPMorphism.id γ) =
      DPMorphism.id (dividedPowers (ι := ι) γ) := sorry

section Composition

variable {C : Type x} [CommSemiring C] {K : Ideal C} {ε : DividedPowers K}

/-- Coefficient maps compose according to the underlying divided-power morphisms. -/
theorem map_comp (f : DPMorphism γ δ) (g : DPMorphism δ ε) :
    map (ι := ι) (g.comp f) = (map (ι := ι) g).comp (map (ι := ι) f) := sorry

end Composition

section RenameNaturality

variable {κ : Type x}

/-- Mapping coefficients commutes with renaming variables. -/
theorem renameDP_naturality (f : DPMorphism γ δ) (g : ι → κ) :
    (map (ι := κ) f).comp (renameDP γ g) =
      (renameDP δ g).comp (map (ι := ι) f) := sorry

end RenameNaturality

end Map


end DPPolynomial
