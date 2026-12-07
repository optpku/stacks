module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import ReasLib.CategoryTheory.Subobject.Cardinal

@[expose] public section

/-!
# Subobject Cardinals of Constant Coproducts

This module records the cardinal monotonicity used when a family of copies of a generator is
enlarged along an embedding of index types. The statements apply to any object; being a
generator is relevant only to their principal applications.
-/

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCoproducts.{w} C]

/-- The subobject cardinal of a constant coproduct with `kappa` summands. The cardinal lives in
the coproduct universe, so its chosen representative can be used directly as the index type. -/
@[stacks 079J "cardinal growth function"]
noncomputable abbrev coproductCardinal (G : C) (kappa : Cardinal.{w}) : Cardinal :=
  Cardinal.mk (Subobject (∐ fun _ : kappa.out ↦ G))

/-- Computing `coproductCardinal` with any index type of cardinality `kappa` gives the same
answer. Thus downstream statements do not depend on the representative selected by `kappa.out`. -/
theorem cardinalMk_coprod_const_eq_coproductCardinal
    (G : C) (kappa : Cardinal.{w}) {I : Type w} (hI : Cardinal.mk I = kappa) :
    Cardinal.mk (Subobject (∐ fun _ : I ↦ G)) = coproductCardinal G kappa := by
  classical
  let e : I ≃ kappa.out := (Cardinal.eq.mp (hI.trans (Cardinal.mk_out kappa).symm)).some
  exact cardinalMk_eq_of_iso (Sigma.whiskerEquiv e (fun _ ↦ Iso.refl G))

/-- Equivalent index types give equal subobject cardinals for the corresponding constant
coproducts. -/
theorem cardinalMk_coprod_const_eq_of_equiv (G : C) {I J : Type w} (e : I ≃ J) :
    Cardinal.mk (Subobject (∐ fun _ : I ↦ G)) =
      Cardinal.mk (Subobject (∐ fun _ : J ↦ G)) :=
  cardinalMk_eq_of_iso (Sigma.whiskerEquiv e (fun _ ↦ Iso.refl G))

/-- An embedding of index types induces a subobject-cardinality inequality between the
corresponding constant coproducts. -/
theorem cardinalMk_coprod_const_le_of_embedding (G : C) {I J : Type w} (e : I ↪ J) :
    Cardinal.mk (Subobject (∐ fun _ : I ↦ G)) ≤
      Cardinal.mk (Subobject (∐ fun _ : J ↦ G)) := by
  have hm := MonoCoprod.mono_map'_of_injective (fun _ : J ↦ G) e e.injective
  exact @cardinalMk_le_of_mono _ _ _ _ (Sigma.map' e (fun _ ↦ 𝟙 G)) hm

/-- A cardinal bound on `Subobject X` gives the corresponding bound between constant
coproducts indexed by canonical small representatives. -/
theorem cardinalMk_coprod_const_le_of_cardinalMk_le
    (G : C) {X : C} {kappa : Cardinal.{max u v}}
    [Small.{w} (Subobject X)] [Small.{w} kappa.out]
    (hX : Cardinal.mk (Subobject X) ≤ kappa) :
    Cardinal.mk (Subobject (∐ fun _ : Shrink.{w} (Subobject X) ↦ G)) ≤
      Cardinal.mk (Subobject (∐ fun _ : Shrink.{w} kappa.out ↦ G)) := by
  classical
  let e := (Cardinal.le_def _ _).mp (hX.trans_eq (Cardinal.mk_out kappa).symm)
  exact cardinalMk_coprod_const_le_of_embedding G
    (((equivShrink (Subobject X)).symm.toEmbedding.trans e.some).trans
      (equivShrink kappa.out).toEmbedding)

/-- Enlarging the number of summands can only enlarge `coproductCardinal`. -/
theorem coproductCardinal_mono (G : C) {kappa lambda : Cardinal.{w}}
    (h : kappa ≤ lambda) :
    coproductCardinal G kappa ≤ coproductCardinal G lambda := by
  classical
  exact cardinalMk_coprod_const_le_of_embedding G ((Cardinal.le_def _ _).mp
    (by simpa only [Cardinal.mk_out] using h)).some

omit [HasZeroMorphisms C] [HasCoproducts.{w} C] in
/-- Monomorphisms also compare the small-universe representatives of subobject cardinals. -/
theorem smallCardinal_le_of_mono {X Y : C}
    [Small.{w} (Subobject X)] [Small.{w} (Subobject Y)] (f : X ⟶ Y) [Mono f] :
    smallCardinal.{w} X ≤ smallCardinal.{w} Y := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (cardinalMk_le_of_mono f)

/-- The normalized growth function takes values in the coproduct universe itself. -/
noncomputable abbrev smallCoproductCardinal (G : C) (κ : Cardinal.{w})
    [Small.{w} (Subobject (∐ fun _ : κ.out ↦ G))] : Cardinal.{w} :=
  smallCardinal.{w} (∐ fun _ : κ.out ↦ G)

/-- Normalization does not change the monotonicity of the coproduct growth function. -/
theorem smallCoproductCardinal_mono (G : C) {κ μ : Cardinal.{w}}
    [Small.{w} (Subobject (∐ fun _ : κ.out ↦ G))]
    [Small.{w} (Subobject (∐ fun _ : μ.out ↦ G))] (h : κ ≤ μ) :
    smallCoproductCardinal G κ ≤ smallCoproductCardinal G μ := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [smallCoproductCardinal, smallCardinal, coproductCardinal,
    Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (coproductCardinal_mono G h)

end CategoryTheory.Subobject


namespace Cardinal.GrowthClosure

open scoped Ordinal

/-- A strict ordinal envelope, with room for the seed, countable sums and one growth step.
No fixed-point assertion about `growth` is used. -/
noncomputable def step (growth : Cardinal.{w} → Cardinal.{w}) (seed : Cardinal.{w})
    (o : Ordinal.{w}) : Ordinal.{w} :=
  (Order.succ (max seed (max aleph0 (max o.card (growth o.card))))).ord

/-- Transfinite budgets; `Ordinal.deriv` is defined by limit recursion even for functions
which are not normal. We use only its recursion equations, never its fixed-point theorem. -/
noncomputable def stage (growth : Cardinal.{w} → Cardinal.{w}) (seed : Cardinal.{w})
    (i : Ordinal.{w}) : Cardinal.{w} :=
  (Ordinal.deriv (step growth seed) i).card

/-- The strict cutoff is the supremum of the budgets at all countable ordinals. -/
noncomputable def bound (growth : Cardinal.{w} → Cardinal.{w}) (seed : Cardinal.{w}) :
    Cardinal.{w} :=
  ⨆ i : Set.Iio (Ordinal.omega 1), stage growth seed i

theorem stage_mono (growth : Cardinal.{w} → Cardinal.{w}) (seed : Cardinal.{w}) :
    Monotone (stage growth seed) :=
  fun _ _ h ↦ Ordinal.card_le_card ((Ordinal.deriv_strictMono _).monotone h)

/-- The next budget strictly dominates the present budget, its growth, and both seeds. -/
theorem max_lt_stage_succ {growth : Cardinal.{w} → Cardinal.{w}}
    (hg : Monotone growth) (seed : Cardinal.{w}) (i : Ordinal.{w}) :
    max seed (max aleph0 (max (stage growth seed i) (growth (stage growth seed i)))) <
      stage growth seed (Order.succ i) := by
  let d := Ordinal.deriv (step growth seed) i
  have hd : d.card ≤ (Order.succ d).card := Ordinal.card_le_card (Order.le_succ d)
  have h := Ordinal.card_le_card
    (Ordinal.iterate_le_nfp (step growth seed) (Order.succ d) 1)
  simp only [Function.iterate_one, step, Cardinal.card_ord] at h
  change _ < (Ordinal.deriv (step growth seed) (Order.succ i)).card
  rw [Ordinal.deriv_succ]
  exact lt_of_le_of_lt
    (max_le_max le_rfl (max_le_max le_rfl (max_le_max hd (hg hd))))
    ((Order.lt_succ _).trans_le h)

theorem stage_lt_bound {growth : Cardinal.{w} → Cardinal.{w}}
    (hg : Monotone growth) (seed : Cardinal.{w}) (i : Set.Iio (Ordinal.omega 1)) :
    stage growth seed i < bound growth seed := by
  have hi := (Cardinal.isSuccLimit_omega 1).succ_lt i.2
  exact ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
    ((max_lt_stage_succ hg seed i).trans_le
      (le_ciSup Cardinal.bddAbove_of_small
        (⟨Order.succ i, hi⟩ : Set.Iio (Ordinal.omega 1))))

/-- All cardinals strictly below the cutoff remain strictly below it after growth. -/
theorem growth_lt_bound {growth : Cardinal.{w} → Cardinal.{w}}
    (hg : Monotone growth) (seed : Cardinal.{w}) {μ : Cardinal.{w}}
    (hμ : μ < bound growth seed) : growth μ < bound growth seed := by
  obtain ⟨i, hi⟩ := (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp hμ
  have his := (Cardinal.isSuccLimit_omega 1).succ_lt i.2
  exact (hg hi.le).trans_lt
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      ((max_lt_stage_succ hg seed i).trans
        (stage_lt_bound hg seed ⟨Order.succ i, his⟩)))

theorem seed_lt_bound {growth : Cardinal.{w} → Cardinal.{w}}
    (hg : Monotone growth) (seed : Cardinal.{w}) : seed < bound growth seed := by
  exact (le_max_left _ _).trans_lt ((max_lt_stage_succ hg seed 0).trans
    (stage_lt_bound hg seed ⟨Order.succ 0,
      (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.omega_pos 1)⟩))

/-- A countable family below the cutoff has a common budget, because the supremum of
countably many countable ordinals is countable. This is stronger than finite-stage bounds. -/
theorem sum_lt_bound {growth : Cardinal.{w} → Cardinal.{w}}
    (hg : Monotone growth) (seed : Cardinal.{w}) (μ : ℕ → Cardinal.{w})
    (hμ : ∀ n, μ n < bound growth seed) : Cardinal.sum μ < bound growth seed := by
  classical
  have hex : ∀ n, ∃ i : Set.Iio (Ordinal.omega 1), μ n < stage growth seed i :=
    fun n ↦ (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp (hμ n)
  choose i hi using hex
  let j : Ordinal.{w} := ⨆ n, (i n).val
  have hj : j < Ordinal.omega 1 := Ordinal.iSup_lt_omega_one (fun n ↦ (i n).2)
  have hjs := (Cardinal.isSuccLimit_omega 1).succ_lt hj
  have hbudget := max_lt_stage_succ hg seed j
  have hω : aleph0 ≤ stage growth seed (Order.succ j) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hbudget.le
  have hterms : ∀ n, μ n ≤ stage growth seed (Order.succ j) := by
    intro n
    exact (hi n).le.trans (stage_mono growth seed
      ((Ordinal.le_iSup (fun n : ℕ ↦ (i n).val) n).trans (Order.le_succ j)))
  calc
    Cardinal.sum μ ≤ Cardinal.sum (fun _ : ℕ ↦ stage growth seed (Order.succ j)) :=
      Cardinal.sum_le_sum _ _ hterms
    _ = stage growth seed (Order.succ j) := by
      simp only [Cardinal.sum_const, Cardinal.lift_id'.{0, w}, Cardinal.mk_nat, Cardinal.lift_aleph0,
        Cardinal.aleph0_mul_eq hω]
    _ < bound growth seed := stage_lt_bound hg seed ⟨Order.succ j, hjs⟩

end Cardinal.GrowthClosure
