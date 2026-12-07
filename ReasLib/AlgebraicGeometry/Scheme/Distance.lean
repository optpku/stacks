module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.Topology.Connected.Basic
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic

@[expose] public section

universe u

open Set TopologicalSpace
open scoped BigOperators

namespace AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} [IsNoetherian Y]

/-- The finite relative codimension between the irreducible closures of two comparable points
of a Noetherian scheme. -/
noncomputable def pointCodim {x y : Y} (h : x ≤ y) : ℕ :=
  ENat.toNat <|
    TopologicalSpace.codimBetween (_root_.toIrreducibleCloseds x)
      (_root_.toIrreducibleCloseds y)
      (toIrreducibleCloseds_le_iff_specializes.mpr (le_iff_specializes.mp h))

/-- Casting `pointCodim h` to `ℕ∞` recovers the relative codimension of the two point
closures. -/
theorem pointCodim_coe {x y : Y} (h : x ≤ y) :
    (pointCodim h : ℕ∞) =
      TopologicalSpace.codimBetween (_root_.toIrreducibleCloseds x)
        (_root_.toIrreducibleCloseds y)
        (toIrreducibleCloseds_le_iff_specializes.mpr (le_iff_specializes.mp h)) := by
  classical
  let T := _root_.toIrreducibleCloseds x
  let T' := _root_.toIrreducibleCloseds y
  let e : IrreducibleCloseds Y ≃o Y := irreducibleSetEquivPoints
  have hex : e T = x := by
    change irreducibleSetEquivPoints (irreducibleSetEquivPoints.symm x) = x
    exact irreducibleSetEquivPoints.apply_symm_apply x
  let f := Y.fromSpecStalk x
  have hp (A : Set.Icc T T') : ∃ p, f p = e A.1 := by
    change e A.1 ∈ Set.range f
    rw [range_fromSpecStalk]
    apply le_iff_specializes.mp
    rw [← hex]
    exact e.monotone A.2.1
  let g (A : Set.Icc T T') : Spec (Y.presheaf.stalk x) := (hp A).choose
  have hg (A : Set.Icc T T') : f (g A) = e A.1 := (hp A).choose_spec
  have hgle (A B : Set.Icc T T') : g A ≤ g B ↔ A ≤ B := by
    change (g B ⤳ g A) ↔ A.1 ≤ B.1
    rw [← f.isEmbedding.isInducing.specializes_iff, hg, hg]
    change e A.1 ≤ e B.1 ↔ A.1 ≤ B.1
    exact e.le_iff_le
  have hgmono : StrictMono g := by
    intro A B hAB
    exact lt_iff_le_not_ge.mpr ⟨(hgle A B).mpr hAB.le,
      fun hBA => hAB.not_ge ((hgle B A).mp hBA)⟩
  have hdim : Order.krullDim (Set.Icc T T') ≤ ringKrullDim (Y.presheaf.stalk x) := by
    calc
      Order.krullDim (Set.Icc T T') ≤ Order.krullDim (Spec (Y.presheaf.stalk x)) :=
        Order.krullDim_le_of_strictMono g hgmono
      _ = Order.krullDim (PrimeSpectrum (Y.presheaf.stalk x))ᵒᵈ :=
        Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum (Y.presheaf.stalk x))
      _ = ringKrullDim (Y.presheaf.stalk x) := Order.krullDim_orderDual
  have hfin : TopologicalSpace.codimBetween T T'
      (toIrreducibleCloseds_le_iff_specializes.mpr (le_iff_specializes.mp h)) ≠ ⊤ := by
    apply ne_of_lt
    apply WithBot.coe_lt_coe.mp
    exact ((Order.coheight_le_krullDim
      (⟨T, le_rfl, toIrreducibleCloseds_le_iff_specializes.mpr
        (le_iff_specializes.mp h)⟩ : Set.Icc T T')).trans hdim).trans_lt ringKrullDim_lt_top
  exact ENat.coe_toNat hfin

namespace Distance

/-- A finite zigzag of integral point closures beginning in `Z` and ending at the point `y`. -/
structure Chain (Z : Closeds Y) (y : Y) where
  /-- The number of bridges in the zigzag. -/
  length : ℕ
  /-- The generic points of the lower irreducible closed subsets `Vᵢ`. -/
  lower : Fin (length + 1) → Y
  /-- The generic points of the upper irreducible closed subsets `Wᵢ`. -/
  upper : Fin (length + 1) → Y
  /-- Each `Vᵢ` is contained in `Wᵢ`. -/
  lower_le_upper : ∀ i, lower i ≤ upper i
  /-- Each `Vᵢ₊₁` is contained in `Wᵢ`. -/
  next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc
  /-- The first lower point lies in the prescribed closed subset. -/
  lower_zero_mem : lower 0 ∈ Z
  /-- The final upper point is the endpoint of the zigzag. -/
  upper_last_eq : upper (Fin.last length) = y

namespace Chain

/-- Append a bridge through a common specialization of the old and new endpoints. -/
def extend {Z : Closeds Y} {y y' : Y} (C : Chain Z y) (z : Y)
    (hzy : z ≤ y) (hzy' : z ≤ y') : Chain Z y' where
  length := C.length + 1
  lower := Fin.snoc C.lower z
  upper := Fin.snoc C.upper y'
  lower_le_upper := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hzy'
    · simpa using C.lower_le_upper j
  next_lower_le_upper := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [C.upper_last_eq] using hzy
    · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using C.next_lower_le_upper j
  lower_zero_mem := by simpa using C.lower_zero_mem
  upper_last_eq := by simp

/-- Construct a distance chain from its two point families, incidence relations, and endpoints. -/
def ofPoints {Z : Closeds Y} {y : Y} (length : ℕ)
    (lower upper : Fin (length + 1) → Y)
    (lower_le_upper : ∀ i, lower i ≤ upper i)
    (next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc)
    (lower_zero_mem : lower 0 ∈ Z) (upper_last_eq : upper (Fin.last length) = y) :
    Chain Z y :=
  { length := length
    lower := lower
    upper := upper
    lower_le_upper := lower_le_upper
    next_lower_le_upper := next_lower_le_upper
    lower_zero_mem := lower_zero_mem
    upper_last_eq := upper_last_eq }

/-- `ofPoints` retains the supplied chain length. -/
@[simp]
theorem ofPoints_length {Z : Closeds Y} {y : Y} (length : ℕ)
    (lower upper : Fin (length + 1) → Y)
    (lower_le_upper : ∀ i, lower i ≤ upper i)
    (next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc)
    (lower_zero_mem : lower 0 ∈ Z) (upper_last_eq : upper (Fin.last length) = y) :
    (ofPoints length lower upper lower_le_upper next_lower_le_upper
      lower_zero_mem upper_last_eq).length = length := rfl

/-- `ofPoints` retains the supplied lower point family. -/
@[simp]
theorem ofPoints_lower {Z : Closeds Y} {y : Y} (length : ℕ)
    (lower upper : Fin (length + 1) → Y)
    (lower_le_upper : ∀ i, lower i ≤ upper i)
    (next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc)
    (lower_zero_mem : lower 0 ∈ Z) (upper_last_eq : upper (Fin.last length) = y) :
    (ofPoints length lower upper lower_le_upper next_lower_le_upper
      lower_zero_mem upper_last_eq).lower = lower := rfl

/-- `ofPoints` retains the supplied upper point family. -/
@[simp]
theorem ofPoints_upper {Z : Closeds Y} {y : Y} (length : ℕ)
    (lower upper : Fin (length + 1) → Y)
    (lower_le_upper : ∀ i, lower i ≤ upper i)
    (next_lower_le_upper : ∀ i : Fin length, lower i.succ ≤ upper i.castSucc)
    (lower_zero_mem : lower 0 ∈ Z) (upper_last_eq : upper (Fin.last length) = y) :
    (ofPoints length lower upper lower_le_upper next_lower_le_upper
      lower_zero_mem upper_last_eq).upper = upper := rfl

/-- The codimension `cᵢ` of the vertical inclusion `Vᵢ ⊆ Wᵢ` in a distance chain. -/
noncomputable def verticalCodim {Z : Closeds Y} {y : Y} (C : Chain Z y)
    (i : Fin (C.length + 1)) : ℕ :=
  pointCodim (C.lower_le_upper i)

/-- The vertical codimension is the relative codimension of the corresponding point closures. -/
theorem verticalCodim_eq {Z : Closeds Y} {y : Y} (C : Chain Z y)
    (i : Fin (C.length + 1)) :
    (C.verticalCodim i : ℕ∞) =
      TopologicalSpace.codimBetween (_root_.toIrreducibleCloseds (C.lower i))
        (_root_.toIrreducibleCloseds (C.upper i))
        (toIrreducibleCloseds_le_iff_specializes.mpr
          (le_iff_specializes.mp (C.lower_le_upper i))) := by
  exact pointCodim_coe (C.lower_le_upper i)

/-- The codimension `bᵢ` of the bridge inclusion `Vᵢ₊₁ ⊆ Wᵢ` in a distance chain. -/
noncomputable def bridgeCodim {Z : Closeds Y} {y : Y} (C : Chain Z y)
    (i : Fin C.length) : ℕ :=
  pointCodim (C.next_lower_le_upper i)

/-- The bridge codimension is the relative codimension of the corresponding point closures. -/
theorem bridgeCodim_eq {Z : Closeds Y} {y : Y} (C : Chain Z y)
    (i : Fin C.length) :
    (C.bridgeCodim i : ℕ∞) =
      TopologicalSpace.codimBetween (_root_.toIrreducibleCloseds (C.lower i.succ))
        (_root_.toIrreducibleCloseds (C.upper i.castSucc))
        (toIrreducibleCloseds_le_iff_specializes.mpr
          (le_iff_specializes.mp (C.next_lower_le_upper i))) := by
  exact pointCodim_coe (C.next_lower_le_upper i)

/-- The cost of a distance chain: its length plus the maximum, over all starting
indices, of the vertical suffix sum minus the bridge suffix sum. -/
noncomputable def cost {Z : Closeds Y} {y : Y} (C : Chain Z y) : ℕ :=
  C.length + Finset.univ.sup (fun i : Fin (C.length + 1) ↦
    (∑ j : Fin (C.length + 1), if i ≤ j then C.verticalCodim j else 0) -
      ∑ j : Fin C.length, if i.val ≤ j.val then C.bridgeCodim j else 0)

/-- The complete finite suffix-sum formula for the cost of a distance chain. -/
theorem cost_eq {Z : Closeds Y} {y : Y} (C : Chain Z y) :
    C.cost = C.length + Finset.univ.sup (fun i : Fin (C.length + 1) ↦
      (∑ j : Fin (C.length + 1), if i ≤ j then C.verticalCodim j else 0) -
        ∑ j : Fin C.length, if i.val ≤ j.val then C.bridgeCodim j else 0) := rfl

end Chain

end Distance

/-- The distance from a point of a Noetherian scheme to a closed subset, defined as the infimum
in `ℕ∞` of the costs of all admissible finite zigzags. -/
noncomputable def distanceTo (Y : Scheme.{u}) [IsNoetherian Y] (Z : Closeds Y) : Y → ℕ∞ :=
  fun y ↦ sInf (Set.range fun C : Distance.Chain Z y ↦ (C.cost : ℕ∞))

/-- Evaluating `distanceTo` gives the infimum of the costs of all distance chains. -/
theorem distanceTo_apply (Y : Scheme.{u}) [IsNoetherian Y] (Z : Closeds Y) (y : Y) :
    Y.distanceTo Z y =
      sInf (Set.range fun C : Distance.Chain Z y ↦ (C.cost : ℕ∞)) := rfl

/-- A distance chain from `Z` to `y` exists exactly when the connected component of `y`
meets `Z`. -/
theorem distanceChain_nonempty_iff_connectedComponent_inter
    (Y : Scheme.{u}) [IsNoetherian Y] (Z : Closeds Y) (y : Y) :
    Nonempty (Distance.Chain Z y) ↔ (connectedComponent y ∩ Z).Nonempty := by
  classical
  constructor
  · rintro ⟨C⟩
    have hcomp {a b : Y} (hab : a ≤ b) : connectedComponent a = connectedComponent b := by
      apply connectedComponent_eq_iff_mem.mpr
      exact isPreconnected_singleton.closure.subset_connectedComponent
        (subset_closure (mem_singleton b))
        (specializes_iff_mem_closure.mp (le_iff_specializes.mp hab))
    have hc (i : Fin (C.length + 1)) :
        connectedComponent (C.lower 0) = connectedComponent (C.upper i) := by
      induction i using Fin.induction with
      | zero => exact hcomp (C.lower_le_upper 0)
      | succ i ih =>
        exact ih.trans ((hcomp (C.next_lower_le_upper i)).symm.trans
          (hcomp (C.lower_le_upper i.succ)))
    have hend := hc (Fin.last C.length)
    rw [C.upper_last_eq] at hend
    exact ⟨C.lower 0, hend ▸ mem_connectedComponent, C.lower_zero_mem⟩
  · rintro ⟨z, hzy, hzZ⟩
    let R : Set Y := {x | Nonempty (Distance.Chain Z x)}
    have hstep {a b : Y} (hab : a ≤ b) : a ∈ R ↔ b ∈ R := by
      constructor
      · rintro ⟨C⟩
        exact ⟨C.extend a le_rfl hab⟩
      · rintro ⟨C⟩
        exact ⟨C.extend a hab le_rfl⟩
    have hclosed (s : Set Y)
        (hs : ∀ {a b : Y}, a ≤ b → (a ∈ s ↔ b ∈ s)) : IsClosed s := by
      have hsrep : s = ⋃ t ∈ {t ∈ irreducibleComponents Y | (t ∩ s).Nonempty}, t := by
        ext x
        constructor
        · intro hx
          exact mem_iUnion.mpr ⟨irreducibleComponent x, mem_iUnion.mpr
            ⟨⟨irreducibleComponent_mem_irreducibleComponents x,
              ⟨x, mem_irreducibleComponent, hx⟩⟩, mem_irreducibleComponent⟩⟩
        · intro hx
          obtain ⟨t, ht⟩ := mem_iUnion.mp hx
          obtain ⟨⟨htcomp, a, hat, has⟩, hxt⟩ := mem_iUnion.mp ht
          have hg := htcomp.1.isGenericPoint_genericPoint
            (isClosed_of_mem_irreducibleComponents t htcomp)
          exact (hs (le_iff_specializes.mpr (hg.specializes hxt))).mpr
            ((hs (le_iff_specializes.mpr (hg.specializes hat))).mp has)
      rw [hsrep]
      exact (NoetherianSpace.finite_irreducibleComponents.subset (fun _ ht => ht.1)).isClosed_biUnion
        (fun t ht => isClosed_of_mem_irreducibleComponents t ht.1)
    have hR : IsClosed R := hclosed R (fun hab => hstep hab)
    have hRc : IsClosed Rᶜ := hclosed Rᶜ (fun hab => not_congr (hstep hab))
    have hRo : IsOpen R := by simpa using hRc.isOpen_compl
    have hzR : z ∈ R := ⟨Distance.Chain.ofPoints 0 (fun _ => z) (fun _ => z)
      (fun _ => le_rfl) (fun i => Fin.elim0 i) hzZ rfl⟩
    rcases isPreconnected_connectedComponent.subset_or_subset hRo hR.isOpen_compl
        disjoint_compl_right (by simp) with h | h
    · exact h mem_connectedComponent
    · exact False.elim ((h hzy) hzR)

/-- The distance to `Z` is infinite exactly on connected components disjoint from `Z`. -/
theorem distanceTo_eq_top_iff (Y : Scheme.{u}) [IsNoetherian Y]
    (Z : Closeds Y) (y : Y) :
    Y.distanceTo Z y = ⊤ ↔ connectedComponent y ∩ Z = ∅ := by
  rw [distanceTo_apply]
  constructor
  · intro htop
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hchain : Nonempty (Distance.Chain Z y) :=
      (distanceChain_nonempty_iff_connectedComponent_inter Y Z y).mpr ⟨z, hz⟩
    obtain ⟨C⟩ := hchain
    have hle : (⊤ : ℕ∞) ≤ (C.cost : ℕ∞) := by
      rw [← htop]
      exact sInf_le ⟨C, rfl⟩
    simpa using hle
  · intro hempty
    letI : IsEmpty (Distance.Chain Z y) :=
      ⟨fun C => by
        have hnon :=
          (distanceChain_nonempty_iff_connectedComponent_inter Y Z y).mp ⟨C⟩
        exact (Set.not_nonempty_iff_eq_empty.mpr hempty) hnon⟩
    simp

/-- Whenever the connected component of `y` meets `Z`, some chain attains the distance. -/
theorem exists_chain_cost_eq_distanceTo (Y : Scheme.{u}) [IsNoetherian Y]
    (Z : Closeds Y) (y : Y) (h : (connectedComponent y ∩ Z).Nonempty) :
    ∃ C : Distance.Chain Z y, (C.cost : ℕ∞) = Y.distanceTo Z y := by
  obtain ⟨C₀⟩ :=
    (distanceChain_nonempty_iff_connectedComponent_inter Y Z y).mpr h
  obtain ⟨C, hC⟩ :=
    exists_minimalFor_of_wellFoundedLT
      (fun _ : Distance.Chain Z y ↦ True) (fun C ↦ C.cost) ⟨C₀, trivial⟩
  refine ⟨C, ?_⟩
  rw [distanceTo_apply]
  apply le_antisymm
  · apply le_sInf
    intro b hb
    obtain ⟨C', rfl⟩ := hb
    exact ENat.coe_le_coe.mpr (hC.le trivial)
  · exact sInf_le ⟨C, rfl⟩

end AlgebraicGeometry.Scheme
