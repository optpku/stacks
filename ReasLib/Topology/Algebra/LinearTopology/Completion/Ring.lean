module

public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.Ring.Ideal
public import ReasLib.Topology.Algebra.LinearTopology.Completion

/-!
# Ring structure on the inverse-limit completion

If `A` is a linearly topologized commutative ring, the module completion `Completion A A`
carries pointwise ring operations, making the canonical map `of` into a ring homomorphism
`coeRingHom : A →+* Completion A A`. Stage projections are likewise ring homomorphisms,
and their kernels are the closures of the extended open ideals.
-/

@[expose] public section

noncomputable section

universe u

open Filter Topology

namespace IsLinearTopology.Completion

variable {A : Type u}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- One in the inverse-limit completion is the unit family of discrete quotients. -/
instance instOne : One (Completion A A) where
  one := ⟨1, fun _ _ h ↦ Submodule.factor_mk h (1 : A)⟩

/-- Pointwise multiplication of compatible families of discrete quotients. -/
instance instMul : Mul (Completion A A) where
  mul x y :=
    ⟨x.1 * y.1, fun U U' h ↦
      (map_mul (Ideal.Quotient.factor h) (x.1 U) (y.1 U)).trans
        (congrArg₂ HMul.hMul (x.2 U U' h) (y.2 U U' h))⟩

/-- Pointwise natural-number powers of compatible families of discrete quotients. -/
instance instPow : Pow (Completion A A) ℕ where
  pow x n :=
    ⟨x.1 ^ n, fun U U' h ↦
      (map_pow (Ideal.Quotient.factor h) (x.1 U) n).trans
        (congrArg (· ^ n) (x.2 U U' h))⟩

/-- Natural-number cast of compatible families of discrete quotients. -/
instance instNatCast : NatCast (Completion A A) where
  natCast n := ⟨n, fun _ _ h ↦ Submodule.factor_mk h (n : A)⟩

/-- Integer cast of compatible families of discrete quotients. -/
instance instIntCast : IntCast (Completion A A) where
  intCast n := ⟨n, fun _ _ h ↦ Submodule.factor_mk h (n : A)⟩

/-- The inverse-limit completion of a linearly topologized ring is a commutative ring
under pointwise operations. -/
instance instCommRing : CommRing (Completion A A) :=
  Subtype.val_injective.commRing (fun x : Completion A A ↦ x.1)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Addition, multiplication, and negation are continuous on the inverse-limit completion. -/
instance instIsTopologicalRing : IsTopologicalRing (Completion A A) := by
  letI : ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      TopologicalSpace (A ⧸ U.1) := fun _ ↦ ⊥
  letI : ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      DiscreteTopology (A ⧸ U.1) := fun _ ↦ ⟨rfl⟩
  let e : Completion A A →+* ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      A ⧸ U.1 :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact
    { toContinuousAdd := ContinuousAdd.induced e
      toContinuousMul := ContinuousMul.induced e
      toContinuousNeg := ContinuousNeg.induced e }

omit [IsTopologicalRing A] in
private theorem continuous_iff_eval {X : Type*} [TopologicalSpace X]
    (f : X → Completion A A) :
    Continuous f ↔ ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      @Continuous X (A ⧸ U.1) _ ⊥ (fun x ↦ (f x).1 U) := by
  change @Continuous X (Completion A A) _
    (TopologicalSpace.induced Subtype.val _) f ↔ _
  simp only [continuous_induced_rng, continuous_iInf_rng, Function.comp_def]

omit [IsTopologicalRing A] in
/-- A neighborhood can be specified at one stage, since open ideals are closed under
finite intersections and the families are compatible. -/
private theorem hasBasis_eval (x : Completion A A) :
    (𝓝 x).HasBasis (fun _ : {U : Submodule A A // IsOpen (U : Set A)} ↦ True)
      (fun U ↦ {y : Completion A A | y.1 U = x.1 U}) := by
  letI : ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      TopologicalSpace (A ⧸ U.1) := fun _ ↦ ⊥
  letI : ∀ U : {U : Submodule A A // IsOpen (U : Set A)},
      DiscreteTopology (A ⧸ U.1) := fun _ ↦ ⟨rfl⟩
  have hn : 𝓝 x =
      ⨅ U : {U : Submodule A A // IsOpen (U : Set A)},
        𝓟 {y : Completion A A | y.1 U = x.1 U} := by
    change @nhds (Completion A A) (TopologicalSpace.induced Subtype.val _) x = _
    rw [nhds_induced, nhds_pi, Filter.pi]
    simp only [Filter.comap_iInf, nhds_discrete, Filter.comap_pure, Filter.comap_principal]
    rfl
  rw [hn]
  letI : Nonempty {U : Submodule A A // IsOpen (U : Set A)} := ⟨⟨⊤, isOpen_univ⟩⟩
  apply Filter.hasBasis_iInf_principal
  intro U V
  let W : {U : Submodule A A // IsOpen (U : Set A)} := ⟨U.1 ⊓ V.1, U.2.inter V.2⟩
  refine ⟨W, ?_, ?_⟩
  · intro y hy
    change y.1 U = x.1 U
    rw [← y.2 W U inf_le_left, ← x.2 W U inf_le_left, hy]
  · intro y hy
    change y.1 V = x.1 V
    rw [← y.2 W V inf_le_right, ← x.2 W V inf_le_right, hy]

/-- The inverse-limit completion is linearly topologized as a module over itself. -/
instance instIsLinearTopology_self : IsLinearTopology (Completion A A) (Completion A A) :=
  by
    let e (U : {U : Submodule A A // IsOpen (U : Set A)}) :
        Completion A A →+* A ⧸ U.1 :=
      { toFun := fun x ↦ x.1 U
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact IsLinearTopology.mk_of_hasBasis (Completion A A)
      (s := fun U ↦ RingHom.ker (e U)) (hasBasis_eval (0 : Completion A A))

/-- The canonical ring homomorphism from a linearly topologized ring to its inverse-limit
completion. -/
def coeRingHom : A →+* Completion A A where
  toFun := of
  map_one' := rfl
  map_mul' := fun _ _ ↦ rfl
  map_zero' := rfl
  map_add' := fun _ _ ↦ rfl

/-- The canonical map `coeRingHom` is continuous. -/
theorem continuous_coeRingHom : Continuous (coeRingHom : A → Completion A A) := by
  apply (continuous_iff_eval _).2
  intro U
  letI : DiscreteTopology (A ⧸ U.1) := QuotientAddGroup.discreteTopology U.2
  rw [← (DiscreteTopology.eq_bot (α := A ⧸ U.1))]
  exact U.1.continuous_mkQ

/-- The underlying function of `coeRingHom` is the canonical module map `of`. -/
theorem coeRingHom_eq_of (a : A) : coeRingHom a = of a := rfl

/-- Projection from the completion onto the discrete quotient ring `A ⧸ I`. -/
def πRingHom (I : Ideal A) (hI : IsOpen (I : Set A)) : Completion A A →+* A ⧸ I where
  toFun := π I hI
  map_one' := rfl
  map_mul' := fun _ _ ↦ rfl
  map_zero' := rfl
  map_add' := fun _ _ ↦ rfl

/-- Stage projection of the canonical map `A → Completion A A` is the quotient map. -/
theorem π_coeRingHom (I : Ideal A) (hI : IsOpen (I : Set A)) (a : A) :
    πRingHom I hI (coeRingHom a) = Ideal.Quotient.mk I a := rfl

/-- The kernel of a stage projection is the closure of the corresponding extended ideal. -/
theorem ker_πRingHom (I : Ideal A) (hI : IsOpen (I : Set A)) :
    RingHom.ker (πRingHom I hI) = (Ideal.map coeRingHom I).closure := by
  letI : TopologicalSpace (A ⧸ I) := ⊥
  letI : DiscreteTopology (A ⧸ I) := ⟨rfl⟩
  have hclosed : IsClosed (RingHom.ker (πRingHom I hI) : Set (Completion A A)) :=
    (isClosed_discrete ({0} : Set (A ⧸ I))).preimage
      ((continuous_iff_eval id).1 continuous_id ⟨I, hI⟩)
  have hle : Ideal.map coeRingHom I ≤ RingHom.ker (πRingHom I hI) := by
    refine Ideal.map_le_iff_le_comap.2 ?_
    intro a ha
    change Ideal.Quotient.mk I a = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  refine le_antisymm ?_ (closure_minimal hle hclosed)
  intro x hx
  change x.1 ⟨I, hI⟩ = 0 at hx
  change x ∈ closure (Ideal.map coeRingHom I : Set (Completion A A))
  refine (mem_closure_iff_nhds_basis (hasBasis_eval x)).2 ?_
  intro U _
  let W : {U : Submodule A A // IsOpen (U : Set A)} := ⟨I ⊓ U.1, hI.inter U.2⟩
  obtain ⟨a, ha⟩ := W.1.mkQ_surjective (x.1 W)
  have haI : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 <| calc
    Ideal.Quotient.mk I a = Submodule.factor (show W.1 ≤ I from inf_le_left)
        (W.1.mkQ a) := rfl
    _ = Submodule.factor (show W.1 ≤ I from inf_le_left) (x.1 W) := congrArg _ ha
    _ = x.1 ⟨I, hI⟩ := x.2 W ⟨I, hI⟩ inf_le_left
    _ = 0 := hx
  refine ⟨coeRingHom a, Ideal.mem_map_of_mem coeRingHom haI, ?_⟩
  change U.1.mkQ a = x.1 U
  calc
    U.1.mkQ a = Submodule.factor (show W.1 ≤ U.1 from inf_le_right)
        (W.1.mkQ a) := rfl
    _ = Submodule.factor (show W.1 ≤ U.1 from inf_le_right) (x.1 W) := congrArg _ ha
    _ = x.1 U := x.2 W U inf_le_right

end IsLinearTopology.Completion
