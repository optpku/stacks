module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Order.Filter.Bases.Finite
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Defs.Induced

/-!
# Restricted power series

Restricted power series over a linearly topologized ring `A` are realized as the inverse limit
of polynomial rings `A ⧸ I` in the variables `σ`, indexed by open ideals `I` of `A`, and equipped
with the inverse-limit topology.
-/

@[expose] public section

universe u v w

noncomputable section

open scoped Topology

namespace RestrictedPowerSeries

/-- An open ideal of a topological ring, viewed as an index of the inverse system
`I ↦ (A ⧸ I)[σ]`. -/
abbrev OpenIdeal (A : Type v) [CommRing A] [TopologicalSpace A] :=
  { I : Ideal A // IsOpen (I : Set A) }

/-- The underlying set of an open ideal is open. -/
theorem isOpen_coe {A : Type v} [CommRing A] [TopologicalSpace A] (I : OpenIdeal A) :
    IsOpen (I.1 : Set A) :=
  I.2

/-- A family of polynomial reductions is compatible when it is functorial along
inclusions of open ideals. -/
def Compatible {σ : Type u} {A : Type v} [CommRing A] [TopologicalSpace A]
    (f : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) : Prop :=
  ∀ (I J : OpenIdeal A) (h : I.1 ≤ J.1),
    MvPolynomial.map (Ideal.Quotient.factor h) (f I) = f J

/-- Unfolding of inverse-system compatibility. -/
theorem compatible_iff {σ : Type u} {A : Type v} [CommRing A] [TopologicalSpace A]
    (f : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) :
    Compatible f ↔
      ∀ (I J : OpenIdeal A) (h : I.1 ≤ J.1),
        MvPolynomial.map (Ideal.Quotient.factor h) (f I) = f J :=
  Iff.rfl

namespace Compatible

variable {σ : Type u} {A : Type v} [CommRing A] [TopologicalSpace A]

/-- The zero family of polynomial reductions is compatible. -/
theorem zero : Compatible (0 : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) := by
  intro I J h
  exact map_zero (MvPolynomial.map (Ideal.Quotient.factor h))

/-- The unit family of polynomial reductions is compatible. -/
theorem one : Compatible (1 : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) := by
  intro I J h
  exact map_one (MvPolynomial.map (Ideal.Quotient.factor h))

/-- The pointwise sum of compatible polynomial families is compatible. -/
theorem add {f g : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)}
    (hf : Compatible f) (hg : Compatible g) : Compatible (f + g) := by
  intro I J h
  change MvPolynomial.map (Ideal.Quotient.factor h) (f I + g I) = f J + g J
  rw [map_add, hf I J h, hg I J h]

/-- The pointwise negation of a compatible polynomial family is compatible. -/
theorem neg {f : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)}
    (hf : Compatible f) : Compatible (-f) := by
  intro I J h
  change MvPolynomial.map (Ideal.Quotient.factor h) (-f I) = -f J
  rw [map_neg, hf I J h]

/-- The pointwise product of compatible polynomial families is compatible. -/
theorem mul {f g : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)}
    (hf : Compatible f) (hg : Compatible g) : Compatible (f * g) := by
  intro I J h
  change MvPolynomial.map (Ideal.Quotient.factor h) (f I * g I) = f J * g J
  rw [map_mul, hf I J h, hg I J h]

/-- Reducing the coefficients of a polynomial modulo every open ideal gives a compatible
family. -/
theorem polynomial (p : MvPolynomial σ A) :
    Compatible (fun I : OpenIdeal A ↦ MvPolynomial.map (Ideal.Quotient.mk I.1) p) := by
  intro I J h
  rw [MvPolynomial.map_map, Ideal.Quotient.factor_comp_mk]

end Compatible

/-- Compatible polynomial families form a subring of the product of polynomial quotient
rings over all open ideals. -/
def compatibleSubring (σ : Type u) (A : Type v) [CommRing A] [TopologicalSpace A] :
    Subring (∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) where
  carrier := Compatible
  zero_mem' := Compatible.zero
  one_mem' := Compatible.one
  add_mem' := Compatible.add
  neg_mem' := Compatible.neg
  mul_mem' := Compatible.mul

end RestrictedPowerSeries

/-- Restricted power series in the variables `σ` over a linearly topologized ring `A`, as the
inverse limit of the discrete polynomial rings `(A ⧸ I)[σ]` over open ideals `I`. For
`σ = Fin r` this is the ring `A{x₁, …, xᵣ}`. -/
def RestrictedPowerSeries (σ : Type u) (A : Type v)
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A] :
    Type (max u v) :=
  { f : ∀ I : RestrictedPowerSeries.OpenIdeal A, MvPolynomial σ (A ⧸ I.1) //
    RestrictedPowerSeries.Compatible f }

namespace RestrictedPowerSeries

variable {σ : Type u} {A : Type v}
variable [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A]

/-- Restricted power series form a commutative ring, with componentwise operations. -/
instance instCommRing : CommRing (RestrictedPowerSeries σ A) :=
  fast_instance% (compatibleSubring σ A).toCommRing

/-- The polynomial ring maps to restricted power series by reducing its coefficients
modulo every open ideal. -/
def polynomialRingHom : MvPolynomial σ A →+* RestrictedPowerSeries σ A :=
  (RingHom.pi fun I : OpenIdeal A ↦ MvPolynomial.map (Ideal.Quotient.mk I.1)).codRestrict
    (compatibleSubring σ A) Compatible.polynomial

/-- Coefficient ring acting by constant polynomials in each component. -/
instance instAlgebra : Algebra A (RestrictedPowerSeries σ A) :=
  (polynomialRingHom.comp MvPolynomial.C).toAlgebra

/-- The canonical `A`-algebra map from the polynomial ring into restricted power series,
reducing coefficients modulo each open ideal. -/
def ofPolynomial : MvPolynomial σ A →ₐ[A] RestrictedPowerSeries σ A where
  toRingHom := polynomialRingHom
  commutes' _ := rfl

/-- Evaluation of a restricted power series at an open ideal, landing in `(A ⧸ I)[σ]`. -/
def component (I : OpenIdeal A) : RestrictedPowerSeries σ A →+* MvPolynomial σ (A ⧸ I.1) :=
  (Pi.evalRingHom (fun J : OpenIdeal A ↦ MvPolynomial σ (A ⧸ J.1)) I).comp
    (compatibleSubring σ A).subtype

/-- Inverse-limit topology: the infimum of the discrete topologies on the polynomial
components `(A ⧸ I)[σ]`. -/
instance instTopologicalSpace : TopologicalSpace (RestrictedPowerSeries σ A) :=
  ⨅ I : OpenIdeal A,
    TopologicalSpace.induced (fun f : RestrictedPowerSeries σ A ↦ f.1 I)
      (⊥ : TopologicalSpace (MvPolynomial σ (A ⧸ I.1)))

/-- The limit topology is the subspace topology from the product of discrete stages. -/
private theorem topology_eq_induced :
    instTopologicalSpace (σ := σ) (A := A) =
      @TopologicalSpace.induced (RestrictedPowerSeries σ A)
        (∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) Subtype.val
        (@Pi.topologicalSpace (OpenIdeal A)
          (fun I ↦ MvPolynomial σ (A ⧸ I.1)) (fun _ ↦ ⊥)) := by
  simp only [instTopologicalSpace, Pi.topologicalSpace, induced_iInf,
    induced_compose, Function.comp_def]

/-- Restricted power series form a topological ring. -/
instance instIsTopologicalRing : IsTopologicalRing (RestrictedPowerSeries σ A) := by
  letI : ∀ I : OpenIdeal A, TopologicalSpace (MvPolynomial σ (A ⧸ I.1)) := fun _ ↦ ⊥
  letI : ∀ I : OpenIdeal A, DiscreteTopology (MvPolynomial σ (A ⧸ I.1)) :=
    fun _ ↦ discreteTopology_bot _
  rw [topology_eq_induced]
  exact Subring.instIsTopologicalRing (compatibleSubring σ A)

/-- The inverse-limit topology on restricted power series is linear. -/
instance instIsLinearTopology :
    IsLinearTopology (RestrictedPowerSeries σ A) (RestrictedPowerSeries σ A) := by
  letI : ∀ I : OpenIdeal A, TopologicalSpace (MvPolynomial σ (A ⧸ I.1)) := fun _ ↦ ⊥
  letI : ∀ I : OpenIdeal A, DiscreteTopology (MvPolynomial σ (A ⧸ I.1)) :=
    fun _ ↦ discreteTopology_bot _
  have hn : 𝓝 (0 : RestrictedPowerSeries σ A) =
      ⨅ I : OpenIdeal A, Filter.principal (RingHom.ker (component (σ := σ) I) : Set _) := by
    simp only [nhds_iInf, nhds_induced, nhds_discrete,
      Filter.comap_pure]
    rfl
  refine IsLinearTopology.mk_of_hasBasis (RestrictedPowerSeries σ A)
    (p := Set.Finite) (s := fun t : Set (OpenIdeal A) ↦ ⨅ I ∈ t, RingHom.ker (component (σ := σ) I)) ?_
  rw [hn]
  convert Filter.hasBasis_iInf_principal_finite
    (fun I : OpenIdeal A ↦
      (RingHom.ker (component (σ := σ) I) : Set (RestrictedPowerSeries σ A))) using 1 <;>
    simp only [Submodule.coe_iInf]

/-- Restricted power series are Hausdorff. -/
instance instT2Space : T2Space (RestrictedPowerSeries σ A) := by
  letI : ∀ I : OpenIdeal A, TopologicalSpace (MvPolynomial σ (A ⧸ I.1)) := fun _ ↦ ⊥
  letI : ∀ I : OpenIdeal A, DiscreteTopology (MvPolynomial σ (A ⧸ I.1)) :=
    fun _ ↦ discreteTopology_bot _
  rw [topology_eq_induced]
  exact (Topology.IsEmbedding.subtypeVal (p := Compatible (σ := σ) (A := A))).t2Space

/-- Restricted power series are complete for the additive right uniformity. -/
instance instCompleteSpace :
    @CompleteSpace (RestrictedPowerSeries σ A)
      (IsTopologicalAddGroup.rightUniformSpace (RestrictedPowerSeries σ A)) := by
  letI : ∀ I : OpenIdeal A, UniformSpace (MvPolynomial σ (A ⧸ I.1)) := fun _ ↦ ⊥
  letI : UniformSpace (RestrictedPowerSeries σ A) :=
    IsTopologicalAddGroup.rightUniformSpace (RestrictedPowerSeries σ A)
  letI : IsUniformAddGroup (RestrictedPowerSeries σ A) :=
    isUniformAddGroup_of_addCommGroup
  have hc : IsClosed {f : ∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1) | Compatible f} := by
    simp only [Compatible, Set.setOf_forall]
    refine isClosed_iInter fun I ↦ isClosed_iInter fun J ↦ isClosed_iInter fun h ↦ ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply I))
      (continuous_apply J)
  let e : RestrictedPowerSeries σ A →+ (∀ I : OpenIdeal A, MvPolynomial σ (A ⧸ I.1)) :=
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hi := AddMonoidHom.isUniformInducing_of_isInducing (f := e)
    (show Topology.IsInducing e from ⟨topology_eq_induced⟩)
  apply hi.completeSpace
  have hr : Set.range e = {f | Compatible f} := by
    ext f
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.2, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [hr]
  exact hc.isComplete

/-- Scalar multiplication by coefficients is continuous on restricted power series. -/
instance instContinuousSMul : ContinuousSMul A (RestrictedPowerSeries σ A) := by
  apply continuousSMul_of_algebraMap
  change @Continuous A (RestrictedPowerSeries σ A) _ instTopologicalSpace
    (algebraMap A (RestrictedPowerSeries σ A))
  rw [continuous_iInf_rng]
  intro I
  rw [continuous_induced_rng]
  change @Continuous A (MvPolynomial σ (A ⧸ I.1)) _ ⊥
    (fun a ↦ MvPolynomial.map (Ideal.Quotient.mk I.1) (MvPolynomial.C a))
  simp only [MvPolynomial.map_C]
  letI : TopologicalSpace (MvPolynomial σ (A ⧸ I.1)) := ⊥
  letI : DiscreteTopology (MvPolynomial σ (A ⧸ I.1)) := discreteTopology_bot _
  letI : TopologicalSpace (A ⧸ I.1) := ⊥
  letI : DiscreteTopology (A ⧸ I.1) := discreteTopology_bot _
  have hq : Continuous (Ideal.Quotient.mk I.1) := by
    apply continuous_of_continuousAt_zero (Ideal.Quotient.mk I.1).toAddMonoidHom
    rw [ContinuousAt, map_zero, nhds_discrete (A ⧸ I.1), Filter.tendsto_pure]
    exact Filter.mem_of_superset (I.2.mem_nhds (I.1.zero_mem))
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  exact (continuous_of_discreteTopology (f := MvPolynomial.C)).comp hq

/-- Extensionality of restricted power series by their open-ideal components. -/
theorem ext {f g : RestrictedPowerSeries σ A}
    (h : ∀ I : OpenIdeal A, component I f = component I g) : f = g := by
  apply Subtype.ext
  exact funext h

/-- Componentwise evaluation of a restricted power series. -/
theorem component_apply (I : OpenIdeal A) (f : RestrictedPowerSeries σ A) :
    component I f = f.1 I :=
  rfl

/-- The canonical polynomial map reduces coefficients modulo each open ideal. -/
theorem ofPolynomial_apply (p : MvPolynomial σ A) (I : OpenIdeal A) :
    component I (ofPolynomial p) = MvPolynomial.map (Ideal.Quotient.mk I.1) p :=
  rfl

/-- Constants are sent to the algebra map of restricted power series. -/
theorem ofPolynomial_C (a : A) :
    ofPolynomial (MvPolynomial.C a) = algebraMap A (RestrictedPowerSeries σ A) a :=
  rfl

/-- Indeterminates remain indeterminates in every polynomial component. -/
theorem ofPolynomial_X (i : σ) (I : OpenIdeal A) :
    component I (ofPolynomial (MvPolynomial.X i)) = MvPolynomial.X i := by
  change MvPolynomial.map (Ideal.Quotient.mk I.1) (MvPolynomial.X i) = _
  exact MvPolynomial.map_X _ _

/-- A continuous coefficient map between complete Hausdorff linearly topologized rings
allows every finite-variable polynomial algebra map to extend uniquely and continuously
to restricted power series. -/
theorem existsUnique_continuousAlgHom
    {r : ℕ} {C : Type w}
    [T2Space A]
    [@CompleteSpace A (IsTopologicalAddGroup.rightUniformSpace A)]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsLinearTopology C C] [T2Space C]
    [@CompleteSpace C (IsTopologicalAddGroup.rightUniformSpace C)] [Algebra A C]
    (hAC : Continuous (algebraMap A C)) (φ : MvPolynomial (Fin r) A →ₐ[A] C) :
    ∃! ψ : RestrictedPowerSeries (Fin r) A →A[A] C,
      ψ.toAlgHom.comp ofPolynomial = φ :=
  sorry

end RestrictedPowerSeries
