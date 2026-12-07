module

public import ReasLib.Algebra.Module.CharacterModule.Evaluation
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.Finiteness.Cardinality

@[expose] public section

noncomputable section

universe u v

namespace CompactCharacters

/-- The finite annihilator in Q/Z, not Q/Z with an assumed compact topology. -/
def Roots (n : ℕ) := {x : AddCircle (1 : ℚ) // n • x = 0}

instance (n : ℕ) : TopologicalSpace (Roots n) := ⊥
instance (n : ℕ) : DiscreteTopology (Roots n) := ⟨rfl⟩

theorem roots_finite (n : ℕ) (hn : n ≠ 0) : Finite (Roots n) := by
  exact (AddCircle.finite_torsion (1 : ℚ) (Nat.pos_of_ne_zero hn)).to_subtype

/-- The rational circle contains all roots required by finite abelian duality. -/
theorem rationalCircle_hasEnoughRoots (n : ℕ) (hn : 0 < n) :
    HasEnoughRootsOfUnity (Multiplicative (AddCircle (1 : ℚ))) n := by
  letI : NeZero n := ⟨hn.ne'⟩
  let ζ : Multiplicative (AddCircle (1 : ℚ)) :=
    Multiplicative.ofAdd ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))
  have hζ : IsPrimitiveRoot ζ n := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact AddCircle.addOrderOf_period_div hn
  refine ⟨⟨ζ, hζ⟩, ?_⟩
  let z : rootsOfUnity n (Multiplicative (AddCircle (1 : ℚ))) := hζ.toRootsOfUnity
  refine ⟨⟨z, fun x ↦ ?_⟩⟩
  have hx : n • x.val.val.toAdd = 0 := by
    have h := x.property
    change x.val ^ n = 1 at h
    exact congrArg (fun y : (Multiplicative (AddCircle (1 : ℚ)))ˣ ↦ y.val.toAdd) h
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp hx
  refine ⟨(m : ℤ), ?_⟩
  apply Subtype.ext
  apply Units.ext
  change (z.val.val ^ (m : ℤ)) = x.val.val
  rw [zpow_natCast]
  change m • ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) = x.val.val.toAdd
  simpa only [← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div, mul_one, mul_one] using he

/-- Finite character groups have the same cardinality as the original group. -/
theorem finite_character_card (A : Type*) [AddCommGroup A] [Finite A] :
    Nat.card (CharacterModule A) = Nat.card A := by
  letI := rationalCircle_hasEnoughRoots (Monoid.exponent (Multiplicative A))
    (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite))
  let e : CharacterModule A ≃
      (Multiplicative A →* (Multiplicative (AddCircle (1 : ℚ)))ˣ) :=
    AddMonoidHom.toMultiplicative.trans (toUnits.monoidHomCongrRightEquiv)
  exact (Nat.card_congr e).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _)

variable (Λ : Type u) [CommRing Λ] [Finite Λ]
variable (M : Type v) [AddCommGroup M] [Module Λ M]

/-- Additive order of the finite coefficient ring annihilates every module. -/
theorem module_annihilated (m : M) : Nat.card Λ • m = 0 := by
  rw [← one_smul Λ m, ← smul_assoc, card_nsmul_eq_zero', zero_smul]

def evaluationCoordinates (χ : CharacterModule M) : M → Roots (Nat.card Λ) :=
  fun m ↦ ⟨χ m, by
    rw [← map_nsmul, module_annihilated Λ M, map_zero]⟩

/-- Keep this compact view separate from discrete character modules. -/
def Dual (Λ : Type u) (M : Type v) [AddCommGroup M] := CharacterModule M

instance : AddCommGroup (Dual Λ M) := inferInstanceAs (AddCommGroup (CharacterModule M))
instance : Module Λ (Dual Λ M) := inferInstanceAs (Module Λ (CharacterModule M))

/-- Pointwise convergence in the product of finite annihilators. -/
instance : TopologicalSpace (Dual Λ M) :=
  TopologicalSpace.induced (evaluationCoordinates Λ M) inferInstance

theorem coordinates_injective : Function.Injective (evaluationCoordinates Λ M) := by
  intro a b h
  apply CharacterModule.ext
  intro m
  exact congrArg Subtype.val (congrFun h m)

/-- Additivity equations cut out a closed subset of the product. -/
theorem coordinates_closed : IsClosed (Set.range (evaluationCoordinates Λ M)) := by
  let z : Roots (Nat.card Λ) := ⟨0, by simp⟩
  let A : Set (Roots (Nat.card Λ) × Roots (Nat.card Λ) × Roots (Nat.card Λ)) :=
    {x | x.1.val = x.2.1.val + x.2.2.val}
  have hr : Set.range (evaluationCoordinates Λ M) =
      {f | f 0 = z} ∩ ⋂ a : M, ⋂ b : M,
        (fun f : M → Roots (Nat.card Λ) ↦ (f (a + b), f a, f b)) ⁻¹' A := by
    ext f
    constructor
    · rintro ⟨χ, rfl⟩
      refine ⟨Subtype.ext χ.map_zero, ?_⟩
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact fun a b ↦ χ.map_add a b
    · rintro ⟨hz, ha⟩
      simp only [Set.mem_iInter, Set.mem_preimage] at ha
      let χ : CharacterModule M :=
        { toFun := fun m ↦ (f m).val
          map_zero' := congrArg Subtype.val hz
          map_add' := ha }
      refine ⟨χ, ?_⟩
      funext m
      apply Subtype.ext
      rfl
  rw [hr]
  exact (isClosed_singleton.preimage (continuous_apply 0)).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      (isClosed_discrete A).preimage
        ((continuous_apply (a + b)).prodMk
          ((continuous_apply a).prodMk (continuous_apply b))))

instance : CompactSpace (Dual Λ M) := by
  letI : Finite (Roots (Nat.card Λ)) := roots_finite _ (Nat.card_pos.ne')
  let h : Topology.IsClosedEmbedding (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ) :=
    ⟨⟨⟨rfl⟩, coordinates_injective Λ M⟩, coordinates_closed Λ M⟩
  exact h.compactSpace

instance : T2Space (Dual Λ M) := by
  exact (show Topology.IsEmbedding (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ) from
    ⟨⟨rfl⟩, coordinates_injective Λ M⟩).t2Space
instance : TotallyDisconnectedSpace (Dual Λ M) := by
  let h : Topology.IsEmbedding (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ) :=
    ⟨⟨rfl⟩, coordinates_injective Λ M⟩
  exact h.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
instance : IsTopologicalAddGroup (Dual Λ M) where
  continuous_add := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro m
    let addRoots : Roots (Nat.card Λ) × Roots (Nat.card Λ) → Roots (Nat.card Λ) :=
      fun x ↦ ⟨x.1.val + x.2.val, by
        rw [nsmul_add, x.1.property, x.2.property, add_zero]⟩
    have hc : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ m) :=
      (continuous_apply (A := fun _ : M ↦ Roots (Nat.card Λ)) m).comp
        (continuous_induced_dom : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ))
    exact (continuous_of_discreteTopology : Continuous addRoots).comp
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  continuous_neg := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro m
    let negRoots : Roots (Nat.card Λ) → Roots (Nat.card Λ) :=
      fun x ↦ ⟨-x.val, by rw [smul_neg, x.property, neg_zero]⟩
    have hc : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ m) :=
      (continuous_apply (A := fun _ : M ↦ Roots (Nat.card Λ)) m).comp
        (continuous_induced_dom : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ))
    exact (continuous_of_discreteTopology : Continuous negRoots).comp hc
instance : ContinuousConstSMul Λ (Dual Λ M) where
  continuous_const_smul r := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro m
    exact (continuous_apply (A := fun _ : M ↦ Roots (Nat.card Λ)) (r • m)).comp
      (continuous_induced_dom : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ))

def evalAt (m : M) : Dual Λ M →+ AddCircle (1 : ℚ) :=
  { toFun := fun χ ↦ (show CharacterModule M from χ) m
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

/-- Evaluation actually lands in a finite coordinate. -/
theorem continuous_coordinate (m : M) :
    Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ m) := by
  exact (continuous_apply (A := fun _ : M ↦ Roots (Nat.card Λ)) m).comp
    (continuous_induced_dom : Continuous (fun χ : Dual Λ M ↦ evaluationCoordinates Λ M χ))

/-- Precomposition on actual characters. -/
def map {N : Type v} [AddCommGroup N] [Module Λ N] (f : M →ₗ[Λ] N) :
    Dual Λ N →ₗ[Λ] Dual Λ M := CharacterModule.dual f

theorem continuous_map {N : Type v} [AddCommGroup N] [Module Λ N]
    (f : M →ₗ[Λ] N) : Continuous (map Λ M f) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  exact continuous_coordinate Λ N (f m)

/-- Finite double duality inverts the actual evaluation map. -/
theorem finite_eval_bijective [Finite M] :
    Function.Bijective (CharacterModule.evalLinear Λ :
      M →ₗ[Λ] CharacterModule (CharacterModule M)) := by
  have hc := finite_character_card M
  haveI : Finite (CharacterModule M) := Nat.finite_of_card_ne_zero (hc ▸ Nat.card_pos.ne')
  have hcc := finite_character_card (CharacterModule M)
  haveI : Finite (CharacterModule (CharacterModule M)) :=
    Nat.finite_of_card_ne_zero (hcc ▸ Nat.card_pos.ne')
  exact (Nat.bijective_iff_injective_and_card _).mpr
    ⟨CharacterModule.evalLinear_injective Λ, (hcc.trans hc).symm⟩

def finiteDoubleDual [Finite M] : M ≃ₗ[Λ] CharacterModule (CharacterModule M) :=
  LinearEquiv.ofBijective (CharacterModule.evalLinear Λ) (finite_eval_bijective Λ M)

theorem finiteDoubleDual_apply [Finite M] (m : M) (χ : CharacterModule M) :
    finiteDoubleDual Λ M m χ = χ m := rfl

/-- Continuous characters of the compact dual, with continuity tested in the
finite annihilator, not all algebraic characters of an infinite compact group. -/
def continuousCharacters : Submodule Λ (CharacterModule (Dual Λ M)) where
  carrier := {χ | Continuous (evaluationCoordinates Λ (Dual Λ M) χ)}
  zero_mem' := by
    change Continuous (evaluationCoordinates Λ (Dual Λ M) 0)
    let z : Roots (Nat.card Λ) := ⟨0, by simp⟩
    have hz : evaluationCoordinates Λ (Dual Λ M) 0 = fun _ ↦ z := by
      funext χ
      apply Subtype.ext
      rfl
    rw [hz]
    exact continuous_const
  add_mem' := by
    intro χ ψ hχ hψ
    let addRoots : Roots (Nat.card Λ) × Roots (Nat.card Λ) → Roots (Nat.card Λ) :=
      fun x ↦ ⟨x.1.val + x.2.val, by
        rw [nsmul_add, x.1.property, x.2.property, add_zero]⟩
    exact (continuous_of_discreteTopology : Continuous addRoots).comp (hχ.prodMk hψ)
  smul_mem' := by
    intro r χ hχ
    exact hχ.comp (continuous_const_smul r)

/-- Continuous double-dual evaluation, defined on the original elements. -/
def continuousEvaluation : M →ₗ[Λ] continuousCharacters Λ M :=
  LinearMap.codRestrict (continuousCharacters Λ M)
    (CharacterModule.evalLinear Λ) (by
      intro m
      exact continuous_coordinate Λ M m)

/-- Continuity at zero forces a character to kill the annihilator of a
finite set of coordinates. -/
theorem continuous_character_finite_support (ψ : continuousCharacters Λ M) :
    ∃ s : Finset M, ∀ χ : Dual Λ M, (∀ m ∈ s, (show CharacterModule M from χ) m = 0) → ψ.val χ = 0 := by
  let z : Roots (Nat.card Λ) := ⟨0, by simp⟩
  have hK : IsOpen {χ : Dual Λ M | ψ.val χ = 0} := by
    have h := (isOpen_discrete ({z} : Set (Roots (Nat.card Λ)))).preimage ψ.property
    convert h using 1
    ext χ
    change ψ.val χ = 0 ↔ evaluationCoordinates Λ (Dual Λ M) ψ.val χ = z
    constructor
    · exact fun h ↦ Subtype.ext h
    · exact fun h ↦ congrArg Subtype.val h
  change @IsOpen (Dual Λ M)
    (TopologicalSpace.induced (evaluationCoordinates Λ M) inferInstance)
    {χ : Dual Λ M | ψ.val χ = 0} at hK
  obtain ⟨V, hV, hVK⟩ := isOpen_induced_iff.mp hK
  have h0 : evaluationCoordinates Λ M (0 : Dual Λ M) ∈ V := by
    exact (Set.ext_iff.mp hVK (0 : CharacterModule M)).mpr ψ.val.map_zero
  obtain ⟨s, U, hU, hUV⟩ := isOpen_pi_iff.mp hV _ h0
  refine ⟨s, fun χ hχ ↦ ?_⟩
  have hχV : evaluationCoordinates Λ M χ ∈ V := by
    apply hUV
    intro m hm
    have he : evaluationCoordinates Λ M χ m = evaluationCoordinates Λ M 0 m := by
      apply Subtype.ext
      exact hχ m hm
    rw [he]
    exact (hU m hm).2
  exact (Set.ext_iff.mp hVK (show CharacterModule M from χ)).mp hχV

/-- Bounded-torsion Pontryagin reflexivity: every continuous character factors
through finitely many coordinates and is evaluation at an element of M. -/
theorem continuousEvaluation_bijective :
    Function.Bijective (continuousEvaluation Λ M) := by
  constructor
  · intro m n h
    apply CharacterModule.evalLinear_injective Λ
    exact congrArg Subtype.val h
  · intro ψ
    obtain ⟨s, hs⟩ := continuous_character_finite_support Λ M ψ
    let N : Submodule Λ M := Submodule.span Λ (s : Set M)
    haveI : Finite N := s.finite_toSet.submoduleSpan Λ
    let r : CharacterModule M →ₗ[Λ] CharacterModule N := CharacterModule.dual N.subtype
    have hr : Function.Surjective r :=
      CharacterModule.dual_surjective_of_injective N.subtype Subtype.val_injective
    have hk : r.toAddMonoidHom.ker ≤ ψ.val.ker := by
      intro χ hχ
      apply hs χ
      intro m hm
      have h := congrArg (fun η : CharacterModule N ↦
        η ⟨m, Submodule.subset_span hm⟩) hχ
      exact h
    let q : CharacterModule (CharacterModule N) :=
      r.toAddMonoidHom.liftOfSurjective hr ⟨ψ.val, hk⟩
    obtain ⟨m, hm⟩ := (finite_eval_bijective Λ N).2 q
    refine ⟨m.val, Subtype.ext ?_⟩
    apply CharacterModule.ext
    intro χ
    change (show CharacterModule M from χ) m.val = ψ.val χ
    calc
      (show CharacterModule M from χ) m.val = q (r χ) := congrArg (fun η : CharacterModule (CharacterModule N) ↦
        η (r χ)) hm
      _ = ψ.val χ := r.toAddMonoidHom.liftOfRightInverse_comp_apply
        (Function.surjInv hr) (Function.rightInverse_surjInv hr) ⟨ψ.val, hk⟩ χ

def continuousDoubleDual : M ≃ₗ[Λ] continuousCharacters Λ M :=
  LinearEquiv.ofBijective (continuousEvaluation Λ M)
    (continuousEvaluation_bijective Λ M)

end CompactCharacters
