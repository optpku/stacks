module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Support
public import ReasLib.AlgebraicGeometry.LocalizedChern.Mixed
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Completion
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical

/-!
# Localized total Chern classes on supported-perfect `K₀`

The canonical mixed cutoff series at bound `1` gives a multiplicative map
from the triangulated Grothendieck group of supported perfect complexes
to ambient degree-zero and positive localized bivariant classes.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.BivariantClass.Cutoff
open AlgebraicGeometry.BivariantClass.Cutoff.Family
open AlgebraicGeometry.LocalizedChern

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

/-- Quasi-compactness of `X`, or of every irreducible component of `X`, together with
support on `Z`, produces a rank-bound localized-Chern situation of bound `1`. -/
theorem situation_ofSupported
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    Situation S δ X i E.obj 1 .rankBound := by
  have hz := RingedSpace.ModuleDerived.IsSupportedOn.restriction_isZero
    E.property.2 (closedImmersionComplement i)
    (fun _ hx ↦ hx)
  letI := RingedSpace.OpenSubspace.Restriction.derivedPullbackComparison_isIso
    X.left.toRingedSpace (closedImmersionComplement i)
  have hzero : CategoryTheory.Limits.IsZero (restrictAway i E.obj) :=
    hz.of_iso (asIso ((RingedSpace.OpenSubspace.Restriction.derivedPullbackComparison
      X.left.toRingedSpace (closedImmersionComplement i)).app E.obj)).symm
  refine ⟨E.property.1,
    Scheme.ModuleDerived.rankBound_of_isZero hzero Nat.zero_lt_one, ?_⟩
  rcases hqc with h | h
  · exact TechnicalCondition.quasiCompact h
  · exact TechnicalCondition.quasiCompactComponents h


/-- The canonical mixed cutoff series of a supported perfect complex, as a family in
`A⁰(X) × ∏_{i≥1} Aⁱ(Z ⟶ X)`. -/
def totalChernValue
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    Family δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 1 :=
  mixedChernClass i (ChernClass.Theory.canonical δ X.hom) E.obj 1 (situation_ofSupported δ i hqc E)

/-- A coefficient of the mixed total Chern-class value is the corresponding mixed
cutoff class. -/
theorem totalChernValue_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) (n : ℕ) :
    totalChernValue δ i hqc E n =
      mixedChernClass i (ChernClass.Theory.canonical δ X.hom) E.obj 1 (situation_ofSupported δ i hqc E) n :=
  rfl

/-- The constant coefficient of a mixed total Chern-class value is the identity class
of `X`. -/
theorem totalChernValue_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    totalChernValue δ i hqc E 0 =
      one δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 0 := by
  exact mixedChernClass_one i (ChernClass.Theory.canonical δ X.hom) E.obj
    (situation_ofSupported δ i hqc E) Nat.zero_lt_one

/-- Every canonical mixed total Chern-class value is central in the cutoff family. -/
theorem totalChernValue_mem_center
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    totalChernValue δ i hqc E ∈
      Set.center (Family δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 1) := sorry

/-- Package a mixed total Chern-class value as a unit of the center of the cutoff family. -/
def totalChernUnitValue
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    (Submonoid.center
      (Family δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 1))ˣ :=
  unitOf δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X)
    (totalChernValue δ i hqc E)
    (totalChernValue_zero δ i hqc E)
    (totalChernValue_mem_center δ i hqc E)

/-- The underlying cutoff family of `totalChernUnitValue` is `totalChernValue`. -/
theorem totalChernUnitValue_val
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    (totalChernUnitValue δ i hqc E).val.val =
      totalChernValue δ i hqc E := by
  rfl

/-- Distinguished-triangle relations lie in the kernel of the free additive lift of
the unit-valued mixed total Chern class. -/
theorem relations_le_ker_totalChernClass
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left)) :
    TriangulatedK0.relations
        (RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) ≤
      (FreeAbelianGroup.lift fun E :
          RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base) ↦
        Additive.ofMul (totalChernUnitValue δ i hqc E)).ker := sorry

/-- The canonical mixed total Chern class as an additive homomorphism into the
additive group of units of the center of the cutoff family. -/
def totalChernClassHom
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left)) :
    K0WithSupport X.left (Set.range i.base) →+
      Additive ((Submonoid.center
        (Family δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 1))ˣ) :=
  TriangulatedK0.lift
    (fun E ↦ Additive.ofMul (totalChernUnitValue δ i hqc E))
    (relations_le_ker_totalChernClass δ i hqc)

/-- The bundled mixed total Chern-class map takes a generator to its packaged mixed
series. -/
theorem totalChernClassHom_of
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    totalChernClassHom δ i hqc (TriangulatedK0.of E) =
      Additive.ofMul (totalChernUnitValue δ i hqc E) := by
  simp [totalChernClassHom, TriangulatedK0.lift, TriangulatedK0.of]

/-- The canonical total localized Chern-class map to the product of ambient degree-zero
and positive localized bivariant classes, obtained by forgetting unit packaging. -/
def totalChernClass
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (a : K0WithSupport X.left (Set.range i.base)) :
    Family δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X) 1 :=
  (totalChernClassHom δ i hqc a).toMul.val.val

/-- A supported-perfect generator maps to its mixed cutoff series. -/
theorem totalChernClass_of
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) :
    totalChernClass δ i hqc (TriangulatedK0.of E) =
      totalChernValue δ i hqc E := by
  unfold totalChernClass
  rw [totalChernClassHom_of]
  exact totalChernUnitValue_val δ i hqc E

/-- On a supported-perfect generator, the degree-zero coefficient is the identity
class of `X` and every positive-degree coefficient is the corresponding localized
Chern class. -/
theorem totalChernClass_apply_of
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (E : RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base)) (n : ℕ) :
    totalChernClass δ i hqc (TriangulatedK0.of E) n =
      mixedChernClass i (ChernClass.Theory.canonical δ X.hom) E.obj 1 (situation_ofSupported δ i hqc E) n := by
  rw [totalChernClass_of]
  rfl

/-- The zero class maps to the convolution unit. -/
theorem totalChernClass_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left)) :
    totalChernClass δ i hqc 0 = 1 := by
  unfold totalChernClass
  rw [map_zero]
  rfl

/-- Addition in supported-perfect `K₀` becomes convolution multiplication of mixed
total Chern classes. -/
theorem totalChernClass_add
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (a b : K0WithSupport X.left (Set.range i.base)) :
    totalChernClass δ i hqc (a + b) =
      totalChernClass δ i hqc a *
        totalChernClass δ i hqc b := by
  unfold totalChernClass
  rw [map_add]
  rfl

/-- The product of two normalized cutoff-one families is normalized in degree zero. -/
private theorem normalized_mul_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (a b : Family δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 1)
    (ha : a 0 = one δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 0)
    (hb : b 0 = one δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 0) :
    (a * b) 0 = one δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 0 := by
  have h : (a * b) 0 =
      ((1 : Family δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 1) * 1) 0 := by
    change mul δ _ a b 0 = mul δ _ (one δ _) (one δ _) 0
    unfold mul
    apply Finset.sum_congr rfl
    intro ij _
    rcases ij with ⟨⟨j, k⟩, hjk⟩
    have hsum := Finset.mem_antidiagonal.mp hjk
    have hj : j = 0 := Nat.eq_zero_of_add_eq_zero_right hsum
    have hk : k = 0 := Nat.eq_zero_of_add_eq_zero_left hsum
    subst j
    subst k
    rw [ha, hb]
  exact h.trans (congrFun (Family.one_mul_axiom δ
    (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X)
    (one δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X))) 0)

/-- Every supported-perfect `K₀` class has normalized total Chern coefficient in degree zero. -/
theorem totalChernClass_constant
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (a : K0WithSupport X.left (Set.range i.base)) :
    totalChernClass δ i hqc a 0 =
      one δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X) 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective
    (TriangulatedK0.relations
      (RingedSpace.ModuleDerived.PerfectSupportedOn (Set.range i.base))) a
  induction b using FreeAbelianGroup.induction_on with
  | zero =>
    rw [map_zero, totalChernClass_zero]
    rfl
  | of E =>
    exact (congrFun (totalChernClass_of δ i hqc E) 0).trans
      (totalChernValue_zero δ i hqc E)
  | neg E _ =>
    change (totalChernClassHom δ i hqc (-TriangulatedK0.of E)).toMul.val.val 0 = _
    rw [map_neg, totalChernClassHom_of]
    exact formalInverse_apply δ _ (totalChernValue δ i hqc E)
  | add b c hb hc =>
    rw [map_add, totalChernClass_add]
    exact normalized_mul_zero δ i _ _ hb hc

/-- Negation in supported-perfect `K₀` becomes formal inversion of mixed total Chern
classes. -/
theorem totalChernClass_neg
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i]
    (hqc : CompactSpace X.left ∨
      ∀ C : irreducibleComponents X.left, IsCompact (C : Set X.left))
    (a : K0WithSupport X.left (Set.range i.base)) :
    totalChernClass δ i hqc (-a) =
      formalInverse δ (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X)
        (totalChernClass δ i hqc a) := by
  have hleft : totalChernClass δ i hqc (-a) * totalChernClass δ i hqc a = 1 := by
    rw [← totalChernClass_add, neg_add_cancel, totalChernClass_zero]
  have hright := mul_formalInverse δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X)
    (totalChernClass δ i hqc a) (totalChernClass_constant δ i hqc a)
  calc
    totalChernClass δ i hqc (-a) =
        totalChernClass δ i hqc (-a) *
          (totalChernClass δ i hqc a *
            formalInverse δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X)
              (totalChernClass δ i hqc a)) := by rw [hright, mul_one]
    _ = formalInverse δ (Over.homMk i rfl : Over.mk (i ≫ X.hom) ⟶ X)
          (totalChernClass δ i hqc a) := by rw [← mul_assoc, hleft, one_mul]

end AlgebraicGeometry.Scheme.K0WithSupport
