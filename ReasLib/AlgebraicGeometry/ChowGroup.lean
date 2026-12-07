module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal
import ReasLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback.Principal
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact.LocallyFinite

/-!
# Rational equivalence and Chow groups

This file defines locally finite sums of pushed-forward principal cycles, rational equivalence,
and Chow groups of cycles of a fixed dimension.
-/

@[expose] public section

open CategoryTheory Function Set Topology

noncomputable section

universe u v

namespace AlgebraicGeometry

/-- The specified reduced generic-point closure inclusion is invertible over an integral
scheme. Reducedness of the target is essential here. -/
theorem Scheme.PointClosure.genericPoint_ι_isIso (X : Scheme.{u}) [IsIntegral X] :
    IsIso (Scheme.PointClosure.ι (genericPoint X)) := by
  letI : Surjective (Scheme.PointClosure.ι (genericPoint X)) := by
    constructor
    rw [← Set.range_eq_univ, Scheme.PointClosure.range_ι,
      (genericPoint_spec X)]
  exact isIso_of_isClosedImmersion_of_surjective _

/-- The canonical comparison uses the prescribed inclusion; it does not select an
isomorphism between merely isomorphic schemes. -/
def Scheme.PointClosure.genericPointIso (X : Scheme.{u}) [IsIntegral X] :
    Scheme.PointClosure.scheme (genericPoint X) ≅ X := by
  letI := Scheme.PointClosure.genericPoint_ι_isIso X
  exact asIso (Scheme.PointClosure.ι (genericPoint X))

@[simp] theorem Scheme.PointClosure.genericPointIso_hom (X : Scheme.{u}) [IsIntegral X] :
    (Scheme.PointClosure.genericPointIso X).hom =
      Scheme.PointClosure.ι (genericPoint X) := rfl

namespace RationalEquivalence

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

/-- The pushforward to `X` of a principal cycle on the reduced closure of a point of
dimension `k + 1` is a degree-`k` cycle. -/
theorem principal_mem_dimensionSubgroup (x : X) (hx : d x = k + 1)
    (f : (Scheme.PointClosure.scheme x).functionFieldˣ) :
    AlgebraicCycle.map (Scheme.PointClosure.ι x)
      (fun y ↦ d (Scheme.PointClosure.ι x y)) d
      (AlgebraicCycle.principal (Scheme.PointClosure.scheme x) f) ∈
        AlgebraicCycle.dimensionSubgroup d k := sorry

/-- The degree-`k` boundary obtained by pushing a principal cycle on the reduced closure of a
point of dimension `k + 1` into `X`. -/
noncomputable def principal (x : X) (hx : d x = k + 1)
    (f : (Scheme.PointClosure.scheme x).functionFieldˣ) : CycleGroup X d k :=
  ⟨AlgebraicCycle.map (Scheme.PointClosure.ι x)
      (fun y ↦ d (Scheme.PointClosure.ι x y)) d
      (AlgebraicCycle.principal (Scheme.PointClosure.scheme x) f),
    principal_mem_dimensionSubgroup d k x hx f⟩

/-- The support of a pushed-forward principal cycle lies in the corresponding point closure. -/
theorem principal_support (x : X) (hx : d x = k + 1)
    (f : (Scheme.PointClosure.scheme x).functionFieldˣ) :
    (CycleGroup.toAlgebraicCycle d k (principal d k x hx f)).support ⊆
      (Scheme.PointClosure.closedSubset x : Set X) := sorry

/-- Principal cycles attached to a locally finite family of point closures have locally finite
supports. -/
theorem locallyFinite_principal_support {J : Type v} (x : J → X)
    (hx : ∀ j, d (x j) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X)) :
    LocallyFinite fun j ↦
      (CycleGroup.toAlgebraicCycle d k (principal d k (x j) (hx j) (f j))).support := by
  exact hlocal.subset fun j ↦ principal_support d k (x j) (hx j) (f j)

/-- The locally finite sum of pushed-forward principal cycles associated to a family of
dimension-`k + 1` point closures. -/
noncomputable def boundary {J : Type v} (x : J → X)
    (hx : ∀ j, d (x j) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X)) :
    CycleGroup X d k :=
  CycleGroup.locallyFiniteSum d k (fun j ↦ principal d k (x j) (hx j) (f j))
    (locallyFinite_principal_support d k x hx f hlocal)

/-- A boundary coefficient is the pointwise finite sum of the corresponding principal-cycle
coefficients. -/
theorem boundary_apply {J : Type v} (x : J → X)
    (hx : ∀ j, d (x j) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X))
    (z : X) :
    CycleGroup.toAlgebraicCycle d k (boundary d k x hx f hlocal) z =
      ∑ᶠ j, CycleGroup.toAlgebraicCycle d k (principal d k (x j) (hx j) (f j)) z := by
  rfl

/-- Under a quasi-compact morphism, a locally finite family of point closures gives a
locally finite family of closures of the image points. -/
theorem locallyFinite_image_pointClosure {T : Scheme.{u}} (g : T ⟶ X)
    [QuasiCompact g] {J : Type v} (x : J → T)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set T)) :
    LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (g (x j)) : Set X) := by
  have himage : LocallyFinite fun j ↦
      g.base '' (Scheme.PointClosure.closedSubset (x j) : Set T) := by
    intro y
    obtain ⟨V, ⟨hVo, hVc⟩, hyV, -⟩ :=
      (PrespectralSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
        (Set.mem_univ y) isOpen_univ
    refine ⟨V, hVo.mem_nhds hyV, ?_⟩
    have hfin := hlocal.finite_nonempty_inter_compact (g.isSpectralMap.2 hVo hVc)
    apply hfin.subset
    rintro j ⟨z, ⟨t, ht, rfl⟩, hz⟩
    exact ⟨t, ht, hz⟩
  apply himage.closure.subset
  intro j
  change closure ({g (x j)} : Set X) ⊆ _
  apply closure_mono
  rintro z rfl
  exact ⟨x j, subset_closure (Set.mem_singleton _), rfl⟩

/-- The boundary supported on image point closures under a quasi-compact morphism has
its usual coefficientwise finite-sum formula. -/
theorem boundary_image_apply {T : Scheme.{u}} (g : T ⟶ X)
    [QuasiCompact g] {J : Type v} (x : J → T)
    (hx : ∀ j, d (g (x j)) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (g (x j))).functionFieldˣ)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set T)) (z : X) :
    CycleGroup.toAlgebraicCycle d k
      (boundary d k (fun j ↦ g (x j)) hx f (locallyFinite_image_pointClosure g x hlocal)) z =
      ∑ᶠ j, CycleGroup.toAlgebraicCycle d k (principal d k (g (x j)) (hx j) (f j)) z := rfl

/-- A degree-`k` cycle is rationally trivial when it is a locally finite sum of pushforwards of
principal cycles from dimension-`k + 1` point closures. -/
def IsRationallyTrivial (α : CycleGroup X d k) : Prop :=
  ∃ (J : Type u) (x : J → X) (hx : ∀ j, d (x j) = k + 1)
      (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ),
    ∃ hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X),
      α = boundary d k x hx f hlocal

/-- Rational triviality is equivalent to admitting an explicit locally finite boundary
presentation. -/
theorem isRationallyTrivial_iff_exists_boundary (α : CycleGroup X d k) :
    IsRationallyTrivial d k α ↔
      ∃ (J : Type u) (x : J → X) (hx : ∀ j, d (x j) = k + 1)
          (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ),
        ∃ hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X),
          α = boundary d k x hx f hlocal := Iff.rfl

/-- The zero cycle is rationally trivial. -/
theorem zero_isRationallyTrivial :
    IsRationallyTrivial d k (0 : CycleGroup X d k) := sorry

/-- A sum of rationally trivial cycles is rationally trivial. -/
theorem add_isRationallyTrivial {a b : CycleGroup X d k}
    (ha : IsRationallyTrivial d k a) (hb : IsRationallyTrivial d k b) :
    IsRationallyTrivial d k (a + b) := sorry

/-- The negative of a rationally trivial cycle is rationally trivial. -/
theorem neg_isRationallyTrivial {a : CycleGroup X d k}
    (ha : IsRationallyTrivial d k a) : IsRationallyTrivial d k (-a) := sorry

/-- The additive subgroup of rationally trivial degree-`k` cycles. -/
def boundaries : AddSubgroup (CycleGroup X d k) where
  carrier := IsRationallyTrivial d k
  zero_mem' := zero_isRationallyTrivial d k
  add_mem' := add_isRationallyTrivial d k
  neg_mem' := neg_isRationallyTrivial d k

/-- Membership in the boundary subgroup is rational triviality. -/
theorem mem_boundaries_iff (α : CycleGroup X d k) :
    α ∈ boundaries d k ↔ IsRationallyTrivial d k α := Iff.rfl

/-- A principal cycle is the boundary of a singleton family of point closures. -/
theorem principal_mem_boundaries (x : X) (hx : d x = k + 1)
    (f : (Scheme.PointClosure.scheme x).functionFieldˣ) :
    principal d k x hx f ∈ boundaries d k := by
  classical
  change IsRationallyTrivial d k _
  refine ⟨PUnit, (fun _ ↦ x), (fun _ ↦ hx), (fun _ ↦ f),
    (locallyFinite_of_finite _), ?_⟩
  apply CycleGroup.toAlgebraicCycle_injective
  apply Function.locallyFinsuppWithin.ext
  intro z
  rw [boundary_apply, finsum_eq_sum_of_fintype]
  simp

/-- Two degree-`k` cycles are rationally equivalent when their difference is rationally
trivial. -/
def RationallyEquivalent (α β : CycleGroup X d k) : Prop :=
  α - β ∈ boundaries d k

/-- Rational equivalence is membership of the difference in the boundary subgroup. -/
theorem rationallyEquivalent_iff_sub_mem (α β : CycleGroup X d k) :
    RationallyEquivalent d k α β ↔ α - β ∈ boundaries d k := Iff.rfl

/-- Integer powers of a rational function multiply its pushed-forward principal cycle. -/
theorem principal_zpow (x : X) (hx : d x = k + 1)
    (f : (Scheme.PointClosure.scheme x).functionFieldˣ) (m : ℤ) :
    principal d k x hx (f ^ m) = m • principal d k x hx f := by
  classical
  let Z := Scheme.PointClosure.scheme x
  have hord (z : Z) : Z.ord (f ^ m : Z.functionFieldˣ) z = m • Z.ord f z := by
    let h : Z.functionFieldˣ →* Multiplicative ℤ :=
      { toFun := fun a ↦ Multiplicative.ofAdd (Z.ord a z)
        map_one' := by
          have h1 := Z.ord_mul (x := z) (one_ne_zero) (one_ne_zero)
          simp only [one_mul] at h1
          change Z.ord (1 : Z.functionField) z = 0
          omega
        map_mul' := fun a b ↦ Z.ord_mul a.ne_zero b.ne_zero }
    exact congrArg Multiplicative.toAdd (map_zpow h f m)
  apply CycleGroup.toAlgebraicCycle_injective
  apply Function.locallyFinsuppWithin.ext
  intro y
  let i := Scheme.PointClosure.ι x
  by_cases hy : y ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hy
    have hpre : i.base ⁻¹' {i z} = {z} := by
      ext w
      exact i.isEmbedding.injective.eq_iff
    change (∑ᶠ w ∈ i.base ⁻¹' {i z}, Z.ord (f ^ m : Z.functionFieldˣ) w *
      (AlgebraicCycle.mapCoeff i (fun w ↦ d (i w)) d w : ℤ)) =
      m • (∑ᶠ w ∈ i.base ⁻¹' {i z}, Z.ord f w *
        (AlgebraicCycle.mapCoeff i (fun w ↦ d (i w)) d w : ℤ))
    rw [hpre, finsum_mem_singleton, finsum_mem_singleton, hord, smul_mul_assoc]
  · have hpre : i.base ⁻¹' {y} = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hw ↦ hy ⟨w, hw⟩
    change (∑ᶠ w ∈ i.base ⁻¹' {y}, Z.ord (f ^ m : Z.functionFieldˣ) w *
      (AlgebraicCycle.mapCoeff i (fun w ↦ d (i w)) d w : ℤ)) =
      m • (∑ᶠ w ∈ i.base ⁻¹' {y}, Z.ord f w *
        (AlgebraicCycle.mapCoeff i (fun w ↦ d (i w)) d w : ℤ))
    simp [hpre]

/-- Weighted principal cycles form a boundary when the point closures themselves are
locally finite. This condition is stronger than local finiteness of cycle supports. -/
theorem weighted_principal_sum_mem_boundaries {J : Type u} (x : J → X)
    (hx : ∀ j, d (x j) = k + 1)
    (f : ∀ j, (Scheme.PointClosure.scheme (x j)).functionFieldˣ) (m : J → ℤ)
    (hlocal : LocallyFinite fun j ↦ (Scheme.PointClosure.closedSubset (x j) : Set X))
    (hsupport : LocallyFinite fun j ↦
      (CycleGroup.toAlgebraicCycle d k (m j • principal d k (x j) (hx j) (f j))).support) :
    CycleGroup.locallyFiniteSum d k (fun j ↦ m j • principal d k (x j) (hx j) (f j))
      hsupport ∈ boundaries d k := by
  change IsRationallyTrivial d k _
  refine ⟨J, x, hx, (fun j ↦ f j ^ m j), hlocal, ?_⟩
  apply CycleGroup.toAlgebraicCycle_injective
  apply Function.locallyFinsuppWithin.ext
  intro z
  rw [CycleGroup.locallyFiniteSum_apply, boundary_apply]
  apply finsum_congr
  intro j
  rw [principal_zpow]


/-- Comparison of the intrinsic principal cycle with the boundary on the reduced
closure of the generic point, using pullback along its canonical inclusion. -/
theorem principal_genericPoint_eq_principalDivisor
    {S X : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] [IsIntegral X] (n : ℤ)
    (hX : p.relativeDimensionFunction δ (genericPoint X) = n) (g : X.functionFieldˣ) :
    @principal X (LocallyOfFiniteType.isLocallyNoetherian p)
      (p.relativeDimensionFunction δ) inferInstance (n - 1) (genericPoint X)
      (by omega)
      ((Scheme.PointClosure.ι (genericPoint X)).functionFieldUnitsMap
        (Scheme.PointClosure.ι_map_genericPoint _) g) = p.principalDivisor δ n hX g := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let Z := Scheme.PointClosure.scheme (genericPoint X)
  let i := Scheme.PointClosure.ι (genericPoint X)
  letI : IsIso i := Scheme.PointClosure.genericPoint_ι_isIso X
  apply CycleGroup.toAlgebraicCycle_injective
  apply Function.locallyFinsuppWithin.ext
  intro y
  obtain ⟨z, rfl⟩ := i.surjective y
  have hpre : i.base ⁻¹' {i z} = {z} := by
    ext w
    exact i.isEmbedding.injective.eq_iff
  have hdegree : i.residueDegree z = 1 := by
    letI : IsIso (i.residueFieldMap z) :=
      Scheme.PointClosure.iota_residueFieldMap_isIso _ z
    unfold Scheme.Hom.residueDegree
    exact Module.finrank_of_bijective_algebraMap
      (ConcreteCategory.bijective_of_isIso (i.residueFieldMap z))
  change (∑ᶠ w ∈ i.base ⁻¹' {i z},
    Z.ord (i.functionFieldUnitsMap (Scheme.PointClosure.ι_map_genericPoint _) g) w *
      (AlgebraicCycle.mapCoeff i (fun w ↦ p.relativeDimensionFunction δ (i w))
        (p.relativeDimensionFunction δ) w : ℤ)) = X.ord g (i z)
  rw [hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true, hdegree, Nat.cast_one, mul_one]
  have hdim : Order.coheight (i z) = Order.coheight z :=
    coheight_eq_of_isOpenImmersion i
  by_cases hz : Order.coheight z = 1
  · have hlength : Module.length (Z.presheaf.stalk z)
        ((Z.presheaf.stalk z) ⧸
          (IsLocalRing.maximalIdeal (X.presheaf.stalk (i z))).map
            (i.stalkMap z).hom) = 1 := by
      rw [IsLocalRing.map_maximalIdeal_of_surjective _
        (ConcreteCategory.bijective_of_isIso (i.stalkMap z)).surjective]
      apply Module.length_eq_one_iff.mpr
      rw [isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
      exact IsLocalRing.maximalIdeal.isMaximal _
    have h := AlgebraicCycle.principal_ord_pullback_of_coheight_one i g z hz (hdim.trans hz)
    rw [hlength] at h
    simpa only [ENat.toNat_one, Int.natCast_one, mul_one] using h
  · rw [Z.ord_eq_zero_of_coheight_neq_one hz,
      X.ord_eq_zero_of_coheight_neq_one (by simpa only [hdim] using hz)]

/-- Intrinsic principal divisors on integral schemes are actual rational boundaries. -/
theorem principalDivisor_mem_boundaries
    {S X : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (p : X ⟶ S) [LocallyOfFiniteType p] [IsIntegral X] (n : ℤ)
    (hX : p.relativeDimensionFunction δ (genericPoint X) = n) (g : X.functionFieldˣ) :
    p.principalDivisor δ n hX g ∈
      @boundaries X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance (n - 1) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  rw [← principal_genericPoint_eq_principalDivisor δ p n hX g]
  exact principal_mem_boundaries _ _ _ _ _

end RationalEquivalence

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

/-- The Chow group of degree-`k` cycles modulo rational equivalence. -/
abbrev ChowGroup (X : Scheme.{u}) [IsLocallyNoetherian X]
    (d : X → ℤ) [IsDimensionFunction d] (k : ℤ) :
    Type u :=
  CycleGroup X d k ⧸ RationalEquivalence.boundaries d k

/-- The canonical quotient homomorphism from degree-`k` cycles to their Chow group. -/
abbrev chowClass : CycleGroup X d k →+ ChowGroup X d k :=
  QuotientAddGroup.mk' (RationalEquivalence.boundaries d k)

/-- The quotient map from cycles to Chow classes is surjective. -/
theorem chowClass_surjective : Function.Surjective (chowClass d k) := sorry

/-- A cycle has zero Chow class exactly when it is rationally trivial. -/
theorem chowClass_eq_zero_iff (α : CycleGroup X d k) :
    chowClass d k α = 0 ↔ RationalEquivalence.IsRationallyTrivial d k α := sorry

/-- Rational equivalence is equality of Chow classes. -/
theorem RationalEquivalence.rationallyEquivalent_iff_chowClass_eq
    (α β : CycleGroup X d k) :
    RationalEquivalence.RationallyEquivalent d k α β ↔
      chowClass d k α = chowClass d k β := sorry

end AlgebraicGeometry
