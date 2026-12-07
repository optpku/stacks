module

public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Gluing Divided Power Structures

This module owns compatibility and gluing data for divided power structures on two ideals of a
commutative ring. It is independent of a chosen category of divided power rings.
-/

universe u

namespace DividedPowers

section

variable {A : Type u} [CommRing A] {I J : Ideal A}

/-- Two divided power structures agree on the intersection of their ideals. -/
@[stacks 07GQ "agreement on the intersection"]
abbrev agreeOnInf (γ : DividedPowers I) (δ : DividedPowers J) : Prop :=
  ∀ n : ℕ, ∀ ⦃x : A⦄, x ∈ I ⊓ J → γ.dpow n x = δ.dpow n x

/-- A divided power structure on the supremum ideal restricts to the given structures along
the identity ring map. -/
@[stacks 07GQ "compatibility on the supremum"]
abbrev compatibleOnSup (γ : DividedPowers I) (δ : DividedPowers J)
    (ε : DividedPowers (I ⊔ J)) : Prop :=
  IsDPMorphism γ ε (RingHom.id A) ∧ IsDPMorphism δ ε (RingHom.id A)

/-- Compatibility on the supremum includes the restriction from the first ideal. -/
theorem compatibleOnSup_left (γ : DividedPowers I) (δ : DividedPowers J)
    {ε : DividedPowers (I ⊔ J)} (hε : compatibleOnSup γ δ ε) :
    IsDPMorphism γ ε (RingHom.id A) := hε.1

/-- Compatibility on the supremum includes the restriction from the second ideal. -/
theorem compatibleOnSup_right (γ : DividedPowers I) (δ : DividedPowers J)
    {ε : DividedPowers (I ⊔ J)} (hε : compatibleOnSup γ δ ε) :
    IsDPMorphism δ ε (RingHom.id A) := hε.2

/-- Lemma 23.2.5 (1) (Tag 07GQ): divided power structures on two ideals agree on their product.
-/
@[stacks 07GQ "(1)"]
theorem coincide_on_mul (γ : DividedPowers I) (δ : DividedPowers J) {n : ℕ} {x : A}
    (hx : x ∈ I * J) :
    γ.dpow n x = δ.dpow n x := by
  rw [← Ideal.smul_eq_mul] at hx
  exact DividedPowers.coincide_on_smul γ δ hx

/-- A common compatible divided power structure on the supremum makes the two restrictions
agree on the intersection. -/
theorem agreeOnInf_of_compatibleOnSup (γ : DividedPowers I) (δ : DividedPowers J)
    {ε : DividedPowers (I ⊔ J)} (hε : compatibleOnSup γ δ ε) :
    agreeOnInf γ δ := by
  intro n x hx
  have h1 := hε.1.dpow_comp (n := n) x hx.1
  have h2 := hε.2.dpow_comp (n := n) x hx.2
  exact (by simpa only [RingHom.id_apply] using h1.symm.trans h2)

namespace Glue

/-- The convolution candidate for gluing divided powers on `I` and `J`. Outside `I ⊔ J` it is
extended by zero, as required by Mathlib's total `DividedPowers.dpow` convention. The internal
choice of a decomposition is hidden behind `dpow_eq_of_add`. -/
noncomputable def dpow (γ : DividedPowers I) (δ : DividedPowers J) : ℕ → A → A :=
  open scoped Classical in fun n x ↦ if hx : x ∈ I ⊔ J then
    -- These local witnesses are the concrete decomposition data required by the total operation;
    -- decomposition independence is exposed by `dpow_eq_of_add` and the uniqueness API below.
    let h := Submodule.mem_sup.mp hx
    let y := Classical.choose h
    let h' := (Classical.choose_spec h).2
    let z := Classical.choose h'
    (Finset.antidiagonal n).sum fun k ↦ γ.dpow k.1 y * δ.dpow k.2 z
  else 0

/-- The convolution formula is independent of the selected decomposition: on `x + y` with
`x ∈ I` and `y ∈ J`, it is the expected sum of products of divided powers. -/
theorem dpow_eq_of_add (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    dpow γ δ n (x + y) =
      (Finset.antidiagonal n).sum fun k ↦ γ.dpow k.1 x * δ.dpow k.2 y := by
  classical
  have hconv (u v : A) (hu : u ∈ I) (hv : v ∈ J) (huv : u + v = x + y) :
      (Finset.antidiagonal n).sum (fun k ↦ γ.dpow k.1 u * δ.dpow k.2 v) =
        (Finset.antidiagonal n).sum (fun k ↦ γ.dpow k.1 x * δ.dpow k.2 y) := by
    let w : A := u - x
    have hwI : w ∈ I := I.sub_mem hu hx
    have hw : w = y - v := by
      calc
        w = (u + v) - x - v := by dsimp [w]; ring
        _ = (x + y) - x - v := by rw [huv]
        _ = y - v := by ring
    have hwJ : w ∈ J := by
      rw [hw]
      exact J.sub_mem hy hv
    have hux : u = x + w := by dsimp [w]; ring
    have hwv : w + v = y := by rw [hw]; ring
    have he : γ.exp w = δ.exp w := by
      ext q
      simpa only [DividedPowers.exp, PowerSeries.coeff_mk] using hagree q ⟨hwI, hwJ⟩
    have heq : γ.exp u * δ.exp v = γ.exp x * δ.exp y := by
      rw [hux, γ.exp_add hx hwI, he, mul_assoc, ← δ.exp_add hwJ hv, hwv]
    have hc := congrArg (PowerSeries.coeff n) heq
    simpa only [PowerSeries.coeff_mul, DividedPowers.exp,
      PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using hc
  have hmem : x + y ∈ I ⊔ J :=
    Ideal.add_mem (I ⊔ J) (Ideal.mem_sup_left hx) (Ideal.mem_sup_right hy)
  let h := Submodule.mem_sup.mp hmem
  let u := Classical.choose h
  let h' := (Classical.choose_spec h).2
  let v := Classical.choose h'
  have hu : u ∈ I := (Classical.choose_spec h).1
  have hv : v ∈ J := (Classical.choose_spec h').1
  have huv : u + v = x + y := (Classical.choose_spec h').2
  unfold dpow
  rw [dif_pos hmem]
  dsimp only
  exact hconv u v hu hv huv

/-- The gluing candidate vanishes outside the supremum ideal. -/
theorem dpow_null (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x : A} (hx : x ∉ I ⊔ J) :
    dpow γ δ n x = 0 := by simp [dpow, hx]

/-- The zeroth gluing operation is one on the supremum ideal. -/
theorem dpow_zero (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {x : A} (hx : x ∈ I ⊔ J) :
    dpow γ δ 0 x = 1 := by
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  rw [Glue.dpow_eq_of_add γ δ hagree hy hz]
  simp [γ.dpow_zero hy, δ.dpow_zero hz]

/-- The first gluing operation is the identity on the supremum ideal. -/
theorem dpow_one (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {x : A} (hx : x ∈ I ⊔ J) :
    dpow γ δ 1 x = x := by
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  rw [Glue.dpow_eq_of_add γ δ hagree hy hz]
  rw [show 1 = 0 + 1 by rfl, Finset.Nat.sum_antidiagonal_succ]
  simp [γ.dpow_zero hy, γ.dpow_one hy, δ.dpow_zero hz, δ.dpow_one hz, add_comm]

/-- Positive gluing operations preserve the supremum ideal. -/
theorem dpow_mem (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x : A} (hn : n ≠ 0) (hx : x ∈ I ⊔ J) :
    dpow γ δ n x ∈ I ⊔ J := by
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  rw [Glue.dpow_eq_of_add γ δ hagree hy hz]
  apply (I ⊔ J).sum_mem
  intro k hk
  have hkn : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := by
      intro h2
      apply hn
      calc
        n = k.1 + k.2 := hkn.symm
        _ = 0 := by simp [h1, h2]
    rw [h1, γ.dpow_zero hy, one_mul]
    exact Ideal.mem_sup_right (δ.dpow_mem h2 hz)
  · by_cases h2 : k.2 = 0
    · rw [h2, δ.dpow_zero hz, mul_one]
      exact Ideal.mem_sup_left (γ.dpow_mem h1 hy)
    · exact (I ⊔ J).mul_mem_left _
        (Ideal.mem_sup_right (δ.dpow_mem h2 hz))

/-- The gluing candidate satisfies the divided-power addition identity. -/
theorem dpow_add (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x y : A} (hx : x ∈ I ⊔ J)
    (hy : y ∈ I ⊔ J) :
    dpow γ δ n (x + y) =
      (Finset.antidiagonal n).sum fun k ↦ dpow γ δ k.1 x * dpow γ δ k.2 y := by
  have hseries (u v : A) (hu : u ∈ I) (hv : v ∈ J) :
      PowerSeries.mk (fun q ↦ dpow γ δ q (u + v)) = γ.exp u * δ.exp v := by
    ext q
    simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, exp,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
      dpow_eq_of_add γ δ hagree (n := q) hu hv
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨s, hs, t, ht, rfl⟩
  have hsum : (u + v) + (s + t) = (u + s) + (v + t) := by ring
  have heq : PowerSeries.mk (fun q ↦ dpow γ δ q ((u + v) + (s + t))) =
      PowerSeries.mk (fun q ↦ dpow γ δ q (u + v)) *
        PowerSeries.mk (fun q ↦ dpow γ δ q (s + t)) := by
    rw [hsum, hseries (u + s) (v + t) (I.add_mem hu hs) (J.add_mem hv ht),
      hseries u v hu hv, hseries s t hs ht, γ.exp_add hu hs, δ.exp_add hv ht]
    ring
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    congrArg (PowerSeries.coeff n) heq

/-- The gluing candidate satisfies the divided-power scalar identity. -/
theorem dpow_mul (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {a x : A} (hx : x ∈ I ⊔ J) :
    dpow γ δ n (a * x) = a ^ n * dpow γ δ n x := by
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
  rw [mul_add, dpow_eq_of_add γ δ hagree (I.mul_mem_left a hu) (J.mul_mem_left a hv),
    dpow_eq_of_add γ δ hagree hu hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [γ.dpow_mul hu, δ.dpow_mul hv]
  have hkn : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
  rw [← hkn, pow_add]
  ring

/-- The gluing candidate satisfies the multiplication identity for divided powers. -/
theorem mul_dpow (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {m n : ℕ} {x : A} (hx : x ∈ I ⊔ J) :
    dpow γ δ m x * dpow γ δ n x =
      Nat.choose (m + n) m * dpow γ δ (m + n) x := sorry

/-- The gluing candidate satisfies the iterated divided-power identity. -/
theorem dpow_comp (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {m n : ℕ} {x : A} (hn : n ≠ 0)
    (hx : x ∈ I ⊔ J) :
    dpow γ δ m (dpow γ δ n x) =
      Nat.uniformBell m n * dpow γ δ (m * n) x := sorry

end Glue

/-- The canonical divided-power structure on `I ⊔ J` obtained by convolving two structures that
agree on `I ⊓ J`. Its operation is explicit; only decomposition independence and the
divided-power laws are proof obligations. -/
@[stacks 07GQ "canonical gluing on the supremum ideal"]
noncomputable def glue (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) : DividedPowers (I ⊔ J) where
  dpow := Glue.dpow γ δ
  dpow_null := Glue.dpow_null γ δ hagree
  dpow_zero := Glue.dpow_zero γ δ hagree
  dpow_one := Glue.dpow_one γ δ hagree
  dpow_mem := Glue.dpow_mem γ δ hagree
  dpow_add := Glue.dpow_add γ δ hagree
  dpow_mul := Glue.dpow_mul γ δ hagree
  mul_dpow := Glue.mul_dpow γ δ hagree
  dpow_comp := Glue.dpow_comp γ δ hagree

/-- The glued operation has the expected convolution formula on a sum of elements from the two
source ideals. -/
@[simp]
theorem glue_dpow_add (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x y : A} (hx : x ∈ I) (hy : y ∈ J) :
    (glue γ δ hagree).dpow n (x + y) =
      (Finset.antidiagonal n).sum fun k ↦ γ.dpow k.1 x * δ.dpow k.2 y :=
  Glue.dpow_eq_of_add γ δ hagree hx hy

/-- On the first ideal, the glued divided powers restrict to the first divided power structure. -/
@[simp]
theorem glue_dpow_of_mem_left (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x : A} (hx : x ∈ I) :
    (glue γ δ hagree).dpow n x = γ.dpow n x := by
  have h := Glue.dpow_eq_of_add γ δ hagree hx J.zero_mem (n := n) (x := x) (y := 0)
  rw [add_zero] at h
  change Glue.dpow γ δ n x = _
  rw [h]
  calc
    _ = (Finset.antidiagonal n).sum (fun k ↦ γ.dpow k.1 x * γ.dpow k.2 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hk0 : k.2 = 0
      · simp [hk0, δ.dpow_zero J.zero_mem, γ.dpow_zero I.zero_mem]
      · rw [δ.dpow_eval_zero hk0, γ.dpow_eval_zero hk0, mul_zero]
    _ = γ.dpow n (x + 0) := (γ.dpow_add hx I.zero_mem).symm
    _ = γ.dpow n x := by rw [add_zero]

/-- On the second ideal, the glued divided powers restrict to the second divided power structure. -/
@[simp]
theorem glue_dpow_of_mem_right (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {n : ℕ} {x : A} (hx : x ∈ J) :
    (glue γ δ hagree).dpow n x = δ.dpow n x := by
  have h := Glue.dpow_eq_of_add γ δ hagree I.zero_mem hx (n := n) (x := 0) (y := x)
  rw [zero_add] at h
  change Glue.dpow γ δ n x = _
  rw [h]
  calc
    _ = (Finset.antidiagonal n).sum (fun k ↦ δ.dpow k.1 0 * δ.dpow k.2 x) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hk0 : k.1 = 0
      · simp [hk0, γ.dpow_zero I.zero_mem, δ.dpow_zero J.zero_mem]
      · rw [γ.dpow_eval_zero hk0, δ.dpow_eval_zero hk0, zero_mul]
    _ = δ.dpow n (0 + x) := (δ.dpow_add J.zero_mem hx).symm
    _ = δ.dpow n x := by rw [zero_add]

/-- The glued divided powers restrict to both given structures. -/
theorem glue_compatibleOnSup (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) :
    compatibleOnSup γ δ (glue γ δ hagree) := by
      constructor
      · refine ⟨?_, ?_⟩
        · simpa using (Ideal.map_id I).le_sup_left
        · intro n x hx
          simpa using (glue_dpow_of_mem_left γ δ hagree hx)
      · refine ⟨?_, ?_⟩
        · simpa using (Ideal.map_id J).le_sup_right
        · intro n x hx
          simpa using (glue_dpow_of_mem_right γ δ hagree hx)

/-- Any compatible divided-power structure on `I ⊔ J` is the explicit glued structure. -/
theorem eq_glue (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) {ε : DividedPowers (I ⊔ J)}
    (hε : compatibleOnSup γ δ ε) : ε = glue γ δ hagree := by
  apply DividedPowers.ext
  intro n x hx
  rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
  have hγ : ∀ q, ε.dpow q y = γ.dpow q y := by
    intro q
    simpa only [RingHom.id_apply] using hε.1.dpow_comp (n := q) y hy
  have hδ : ∀ q, ε.dpow q z = δ.dpow q z := by
    intro q
    simpa only [RingHom.id_apply] using hε.2.dpow_comp (n := q) z hz
  calc
    ε.dpow n (y + z) = (Finset.antidiagonal n).sum
        (fun k ↦ ε.dpow k.1 y * ε.dpow k.2 z) :=
      ε.dpow_add (Ideal.mem_sup_left hy) (Ideal.mem_sup_right hz)
    _ = (Finset.antidiagonal n).sum
        (fun k ↦ γ.dpow k.1 y * δ.dpow k.2 z) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hγ, hδ]
    _ = (glue γ δ hagree).dpow n (y + z) :=
      (Glue.dpow_eq_of_add γ δ hagree hy hz).symm

/-- Lemma 23.2.5 (2) (Tag 07GQ): divided power structures which agree on their intersection
glue uniquely to their supremum ideal. -/
@[stacks 07GQ]
theorem existsUnique_sup_of_agreeOnInf (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) :
    ∃! ε : DividedPowers (I ⊔ J), compatibleOnSup γ δ ε := by
  refine ⟨glue γ δ hagree, glue_compatibleOnSup γ δ hagree, ?_⟩
  intro ε hε
  exact eq_glue γ δ hagree hε

/-- Compatible divided power structures on the supremum are uniquely determined by their two
restrictions. -/
theorem eq_of_compatibleOnSup (γ : DividedPowers I) (δ : DividedPowers J)
    {ε ε' : DividedPowers (I ⊔ J)}
    (hε : compatibleOnSup γ δ ε) (hε' : compatibleOnSup γ δ ε') :
    ε = ε' := by
      have hagree : agreeOnInf γ δ := agreeOnInf_of_compatibleOnSup γ δ hε
      exact (eq_glue γ δ hagree hε).trans (eq_glue γ δ hagree hε').symm

/-- Divided power structures which agree on their intersection admit a compatible structure on
their supremum ideal. -/
theorem exists_sup_of_agreeOnInf (γ : DividedPowers I) (δ : DividedPowers J)
    (hagree : agreeOnInf γ δ) :
    ∃ ε : DividedPowers (I ⊔ J), compatibleOnSup γ δ ε :=
  ⟨glue γ δ hagree, glue_compatibleOnSup γ δ hagree⟩

/-- The unique gluing condition for divided powers on a supremum ideal is equivalent to agreement
on the intersection. -/
theorem existsUnique_sup_iff_agreeOnInf (γ : DividedPowers I) (δ : DividedPowers J) :
    (∃! ε : DividedPowers (I ⊔ J), compatibleOnSup γ δ ε) ↔ agreeOnInf γ δ := by
  constructor
  · rintro ⟨ε, hε, _⟩
    exact agreeOnInf_of_compatibleOnSup γ δ hε
  · intro hagree
    exact existsUnique_sup_of_agreeOnInf γ δ hagree

end

end DividedPowers
