module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Irreducible

/-!
# Explicit finite-type fibre constructions

Finite-type domain maps whose closed fibres realize prescribed irreducible-component
behaviour over polynomial rings.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial MvPolynomial PrimeSpectrum

namespace ProductFibre

/-- The Laurent relation `X 0 * X 1 - 1` presenting `k[x, x⁻¹]`. -/
def relation (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  X 0 * X 1 - 1

/-- `ProductFibre.relation` is `X 0 * X 1 - 1`. -/
theorem relation_eq (k : Type u) [CommRing k] :
    relation k = X 0 * X 1 - 1 :=
  rfl

/-- The domain `k[x, y] ⧸ (x y - 1)`, a finite-type presentation of `k[x, x⁻¹]`. -/
abbrev UnitRing (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {relation k}

/-- The polynomial ring in `n` variables, used for fibres with exactly `n` components. -/
abbrev ProductRing (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  MvPolynomial (Fin n) k

/-- The product of the indeterminates in `ProductFibre.ProductRing`. -/
def coord (k : Type u) [CommRing k] (n : ℕ) : MvPolynomial (Fin n) k :=
  ∏ i, X i

/-- `ProductFibre.coord k n` is the product of the indeterminates. -/
theorem coord_eq (k : Type u) [CommRing k] (n : ℕ) :
    coord k n = ∏ i, X i :=
  rfl

/-- The `k`-algebra map `k[x] → k[x, x⁻¹]` sending `Polynomial.X` to the class of `X 0`. -/
def algebraMapUnit (k : Type u) [CommRing k] :
    Polynomial k →ₐ[k] UnitRing k :=
  Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {relation k}) (X 0))

/-- `ProductFibre.algebraMapUnit` sends `Polynomial.X` to the class of `X 0`. -/
theorem algebraMapUnit_X (k : Type u) [CommRing k] :
    algebraMapUnit k Polynomial.X =
      Ideal.Quotient.mk (Ideal.span {relation k}) (X 0) := by
  simp [algebraMapUnit]

/-- `ProductFibre.algebraMapUnit` is of finite type. -/
theorem algebraMapUnit_finiteType (k : Type u) [CommRing k] :
    (algebraMapUnit k).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType
    (f := Algebra.algebraMap k (Polynomial k))
  have h : (algebraMapUnit k).toRingHom.comp (Algebra.algebraMap k (Polynomial k)) =
      Algebra.algebraMap k (UnitRing k) := by
    exact RingHom.ext fun a ↦ (algebraMapUnit k).commutes a
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

/-- `ProductFibre.algebraMapUnit` is injective. -/
theorem algebraMapUnit_injective (k : Type u) [Field k] :
    Function.Injective (algebraMapUnit k) := by
  let K := FractionRing (Polynomial k)
  let z : K := Algebra.algebraMap (Polynomial k) K Polynomial.X
  have hz : z ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective (Polynomial k) K).ne Polynomial.X_ne_zero
  let f : MvPolynomial (Fin 2) k →ₐ[k] K :=
    MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then z else z⁻¹
  have hf : Ideal.span {relation k} ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.span_le]
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change f (relation k) = 0
    simp [f, relation, mul_inv_cancel₀ hz]
  let r : UnitRing k →ₐ[k] K :=
    Ideal.Quotient.liftₐ (Ideal.span {relation k}) f (fun _ hp ↦ hf hp)
  have h : r.comp (algebraMapUnit k) = IsScalarTower.toAlgHom k (Polynomial k) K := by
    apply Polynomial.algHom_ext
    simp [r, algebraMapUnit, f, z]
  intro p q hpq
  apply IsFractionRing.injective (Polynomial k) K
  have := congrArg r hpq
  simpa only [← AlgHom.comp_apply, h, IsScalarTower.toAlgHom_apply] using this

/-- The Laurent presentation `k[x, y] ⧸ (x y - 1)` is a domain. -/
instance instIsDomain_unitRing (k : Type u) [Field k] : IsDomain (UnitRing k) := by
  have h : Irreducible (relation k) := by
    rw [relation_eq, sub_eq_add_neg]
    apply MvPolynomial.irreducible_mul_X_add
    · simp
    · simp
    · simp
    · exact isUnit_one.neg.isRelPrime_right
  exact (Ideal.Quotient.isDomain_iff_prime (Ideal.span {relation k})).mpr
    (Ideal.isPrime_span_singleton_of_prime h.prime)

/-- The `k`-algebra map `k[x] → k[T_0, …, T_{n-1}]` sending `Polynomial.X` to
`ProductFibre.coord`. -/
def algebraMapProduct (k : Type u) [CommRing k] (n : ℕ) :
    Polynomial k →ₐ[k] ProductRing k n :=
  Polynomial.aeval (coord k n)

/-- `ProductFibre.algebraMapProduct` sends `Polynomial.X` to `ProductFibre.coord`. -/
theorem algebraMapProduct_X (k : Type u) [CommRing k] (n : ℕ) :
    algebraMapProduct k n Polynomial.X = coord k n := by
  simp [algebraMapProduct]

/-- `ProductFibre.algebraMapProduct` is of finite type. -/
theorem algebraMapProduct_finiteType (k : Type u) [CommRing k] (n : ℕ) :
    (algebraMapProduct k n).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType
    (f := Algebra.algebraMap k (Polynomial k))
  have h : (algebraMapProduct k n).toRingHom.comp (Algebra.algebraMap k (Polynomial k)) =
      Algebra.algebraMap k (ProductRing k n) := by
    exact RingHom.ext fun a ↦ (algebraMapProduct k n).commutes a
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

/-- For `0 < n`, the product-coordinate map `k[x] → k[T_i]` is injective. -/
theorem algebraMapProduct_injective (k : Type u) [Field k] {n : ℕ} (hn : 0 < n) :
    Function.Injective (algebraMapProduct k n) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let r : ProductRing k n →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i ↦ if i = i₀ then Polynomial.X else 1
  have h : r.comp (algebraMapProduct k n) = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [r, algebraMapProduct, coord, Finset.prod_ite_eq']
  intro p q hpq
  have := congrArg r hpq
  simpa only [← AlgHom.comp_apply, h, AlgHom.id_apply] using this

/-- The closed fibre `A / x A` of `ProductFibre.algebraMapUnit`. -/
abbrev closedFibreUnit (k : Type u) [CommRing k] : Type u :=
  UnitRing k ⧸ Ideal.span {algebraMapUnit k Polynomial.X}

/-- The class of the image of `Polynomial.X` vanishes in `ProductFibre.closedFibreUnit`. -/
theorem closedFibreUnit_mk_X (k : Type u) [CommRing k] :
    Ideal.Quotient.mk (Ideal.span {algebraMapUnit k Polynomial.X})
      (algebraMapUnit k Polynomial.X) = 0 := by
  exact Ideal.Quotient.mk_singleton_self _

/-- The closed fibre `A / x A` of `ProductFibre.algebraMapProduct`. -/
abbrev closedFibreProduct (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  ProductRing k n ⧸ Ideal.span {algebraMapProduct k n Polynomial.X}

/-- The class of the image of `Polynomial.X` vanishes in `ProductFibre.closedFibreProduct`. -/
theorem closedFibreProduct_mk_X (k : Type u) [CommRing k] (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {algebraMapProduct k n Polynomial.X})
      (algebraMapProduct k n Polynomial.X) = 0 := by
  exact Ideal.Quotient.mk_singleton_self _

/-- For every `n`, the two explicit finite-type domain maps have zero-fibre
component counts matching the zero and positive cases of `n`. -/
theorem closedFibre_ncard (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ) :
    (n = 0 →
      Function.Injective (algebraMapUnit k) ∧
        (algebraMapUnit k).FiniteType ∧
        IsDomain (UnitRing k) ∧
        (irreducibleComponents (PrimeSpectrum (closedFibreUnit k))).encard = (0 : ℕ∞)) ∧
    (0 < n →
      Function.Injective (algebraMapProduct k n) ∧
        (algebraMapProduct k n).FiniteType ∧
        IsDomain (ProductRing k n) ∧
        (irreducibleComponents (PrimeSpectrum (closedFibreProduct k n))).encard =
          (n : ℕ∞)) :=
  sorry

end ProductFibre

namespace AllClosedFibres

/-- The image of `Polynomial.X` in `k[s, t]`: `ST (ST + 1)` in characteristic `2`,
and `(ST) ^ 2` otherwise. -/
def coord (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  let u := X 0 * X 1
  if ringChar k = 2 then u * (u + 1) else u ^ 2

/-- Unfolding of `AllClosedFibres.coord`. -/
theorem coord_eq (k : Type u) [CommRing k] :
    coord k =
      let u := X 0 * X 1
      if ringChar k = 2 then u * (u + 1) else u ^ 2 :=
  rfl

/-- The domain `k[s, t]` of the universally reducible-fibre construction. -/
abbrev Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k

/-- The `k[x]`-algebra map sending `Polynomial.X` to `AllClosedFibres.coord`. -/
def algebraMap (k : Type u) [CommRing k] : Polynomial k →ₐ[k] Ring k :=
  Polynomial.aeval (coord k)

/-- `AllClosedFibres.algebraMap` sends `Polynomial.X` to `AllClosedFibres.coord`. -/
theorem algebraMap_X (k : Type u) [CommRing k] :
    algebraMap k Polynomial.X = coord k := by
  simp [algebraMap]

/-- `AllClosedFibres.algebraMap` is of finite type. -/
theorem algebraMap_finiteType (k : Type u) [CommRing k] :
    (algebraMap k).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType
    (f := Algebra.algebraMap k (Polynomial k))
  have h : (algebraMap k).toRingHom.comp (Algebra.algebraMap k (Polynomial k)) =
      Algebra.algebraMap k (Ring k) := by
    exact RingHom.ext fun a ↦ (algebraMap k).commutes a
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

/-- `AllClosedFibres.algebraMap` is injective. -/
theorem algebraMap_injective (k : Type u) [Field k] :
    Function.Injective (algebraMap k) := by
  let r : Ring k →ₐ[k] Polynomial k :=
    MvPolynomial.aeval fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 1
  let q : Polynomial k :=
    if ringChar k = 2 then Polynomial.X * (Polynomial.X + 1) else Polynomial.X ^ 2
  have h : r.comp (algebraMap k) = Polynomial.aeval q := by
    apply Polynomial.algHom_ext
    by_cases hc : ringChar k = 2 <;> simp [r, algebraMap, coord, q, hc]
  have hq : q.natDegree = 2 := by
    by_cases hc : ringChar k = 2
    · dsimp only [q]
      rw [if_pos hc]
      change (Polynomial.X * (Polynomial.X + Polynomial.C 1) : Polynomial k).natDegree = 2
      rw [Polynomial.natDegree_mul' (by
        rw [Polynomial.leadingCoeff_X, Polynomial.leadingCoeff_X_add_C]
        exact mul_ne_zero one_ne_zero one_ne_zero), Polynomial.natDegree_X,
        Polynomial.natDegree_X_add_C]
    · simp [q, hc]
  apply (injective_iff_map_eq_zero (algebraMap k)).mpr
  intro p hp
  have hcomp : p.comp q = 0 := by
    have := congrArg r hp
    simpa only [← AlgHom.comp_apply, h, map_zero, Polynomial.comp_eq_aeval] using this
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with hp | ⟨_, hc⟩
  · exact hp
  · have := congrArg Polynomial.natDegree hc
    simp [hq] at this

/-- The closed fibre `A / (x - α) A` of `AllClosedFibres.algebraMap`. -/
abbrev closedFibre (k : Type u) [CommRing k] (α : k) : Type u :=
  Ring k ⧸ Ideal.span {algebraMap k (Polynomial.X - Polynomial.C α)}

/-- The class of `Polynomial.X - Polynomial.C α` vanishes in the closed fibre. -/
theorem closedFibre_mk_X_sub_C (k : Type u) [CommRing k] (α : k) :
    Ideal.Quotient.mk (Ideal.span {algebraMap k (Polynomial.X - Polynomial.C α)})
      (algebraMap k (Polynomial.X - Polynomial.C α)) = 0 := by
  exact Ideal.Quotient.mk_singleton_self _

/-- Every scalar closed fibre is nonempty and not irreducible. -/
theorem closedFibre_reducible (k : Type u) [Field k] [IsAlgClosed k] :
    Function.Injective (algebraMap k) ∧
      (algebraMap k).FiniteType ∧
      IsDomain (Ring k) ∧
      ∀ α : k, Nonempty (PrimeSpectrum (closedFibre k α)) ∧
        ¬ IrreducibleSpace (PrimeSpectrum (closedFibre k α)) :=
  sorry

end AllClosedFibres

namespace OriginFibre

/-- The domain `k[u, v, w]` of the exceptional-origin construction. -/
abbrev Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k

/-- The map `k[x, y] → k[u, v, w]` sending `(x, y)` to `(u v, u w)`. -/
def algebraMap (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] Ring k :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    if i = 0 then X (0 : Fin 3) * X 1 else X (0 : Fin 3) * X 2

/-- `OriginFibre.algebraMap` sends `X 0` to `X 0 * X 1`. -/
theorem algebraMap_X0 (k : Type u) [CommRing k] :
    algebraMap k (X 0) = X (0 : Fin 3) * X 1 := by
  simp [algebraMap]

/-- `OriginFibre.algebraMap` sends `X 1` to `X 0 * X 2`. -/
theorem algebraMap_X1 (k : Type u) [CommRing k] :
    algebraMap k (X 1) = X (0 : Fin 3) * X 2 := by
  simp [algebraMap]

/-- `OriginFibre.algebraMap` is of finite type. -/
theorem algebraMap_finiteType (k : Type u) [CommRing k] :
    (algebraMap k).FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType
    (f := Algebra.algebraMap k (MvPolynomial (Fin 2) k))
  have h : (algebraMap k).toRingHom.comp (Algebra.algebraMap k (MvPolynomial (Fin 2) k)) =
      Algebra.algebraMap k (Ring k) := by
    exact RingHom.ext fun a ↦ (algebraMap k).commutes a
  rw [h, RingHom.finiteType_algebraMap]
  infer_instance

/-- `OriginFibre.algebraMap` is injective. -/
theorem algebraMap_injective (k : Type u) [Field k] :
    Function.Injective (algebraMap k) := by
  let r : Ring k →ₐ[k] MvPolynomial (Fin 2) k :=
    MvPolynomial.aeval fun i : Fin 3 ↦
      if i = 0 then 1 else if i = 1 then X 0 else X 1
  have h : r.comp (algebraMap k) = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [r, algebraMap]
  intro p q hpq
  have := congrArg r hpq
  simpa only [← AlgHom.comp_apply, h, AlgHom.id_apply] using this

/-- The closed fibre `A / (x - α, y - β) A` of `OriginFibre.algebraMap`. -/
abbrev closedFibre (k : Type u) [CommRing k] (α β : k) : Type u :=
  Ring k ⧸
    Ideal.span
      {algebraMap k (X 0 - MvPolynomial.C α), algebraMap k (X 1 - MvPolynomial.C β)}

/-- The image of `X 0 - C α` vanishes in the closed fibre. -/
theorem closedFibre_mk_X0_sub_C (k : Type u) [CommRing k] (α β : k) :
    Ideal.Quotient.mk
        (Ideal.span
          {algebraMap k (X 0 - MvPolynomial.C α),
            algebraMap k (X 1 - MvPolynomial.C β)})
        (algebraMap k (X 0 - MvPolynomial.C α)) =
      0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- The image of `X 1 - C β` vanishes in the closed fibre. -/
theorem closedFibre_mk_X1_sub_C (k : Type u) [CommRing k] (α β : k) :
    Ideal.Quotient.mk
        (Ideal.span
          {algebraMap k (X 0 - MvPolynomial.C α),
            algebraMap k (X 1 - MvPolynomial.C β)})
        (algebraMap k (X 1 - MvPolynomial.C β)) =
      0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Fibres away from the origin are irreducible, while the origin fibre is
nonempty and not irreducible. -/
theorem closedFibre_irreducible_of_ne_zero (k : Type u) [Field k] [IsAlgClosed k] :
    Function.Injective (algebraMap k) ∧
      (algebraMap k).FiniteType ∧
      IsDomain (Ring k) ∧
      (∀ α β : k, (α, β) ≠ (0, 0) →
        IrreducibleSpace (PrimeSpectrum (closedFibre k α β))) ∧
      Nonempty (PrimeSpectrum (closedFibre k 0 0)) ∧
      ¬ IrreducibleSpace (PrimeSpectrum (closedFibre k 0 0)) :=
  sorry

end OriginFibre
