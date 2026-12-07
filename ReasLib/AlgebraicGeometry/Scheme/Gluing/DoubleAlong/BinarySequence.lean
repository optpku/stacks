module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericFiber

/-!
# The spectrum of a countable product of binary fields

This file constructs the spectrum of the countable product of copies of `ZMod 2` and the
scheme obtained by doubling a nonisolated point along its open complement.
-/

@[expose] public section

open CategoryTheory PrimeSpectrum
open scoped AlgebraicGeometry PrimeSpectrum

noncomputable section

namespace AlgebraicGeometry.BinarySequenceSpectrum

/-- The ring of binary sequences with pointwise operations. -/
@[stacks 03HY]
abbrev CoordinateRing :=
  ℕ → ZMod 2

/-- Binary sequences form a Boolean ring under pointwise operations. -/
instance instBooleanRingCoordinateRing : BooleanRing CoordinateRing :=
  { (inferInstance : Ring CoordinateRing) with
    isIdempotentElem := fun a ↦ by
      funext n
      let z := a n
      change z * z = z
      have hz : z.val = 0 ∨ z.val = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (ZMod.val_lt z))
      rw [← ZMod.natCast_zmod_val z]
      rcases hz with hz | hz <;> simp [hz] }

/-- The affine spectrum of the ring of binary sequences. -/
@[stacks 03HY]
abbrev spectrum : Scheme :=
  Spec (CommRingCat.of CoordinateRing)

/-- Evaluation of a binary sequence at one coordinate. -/
@[stacks 03HY]
abbrev projection (n : ℕ) : CoordinateRing →+* ZMod 2 :=
  Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) n

/-- The point of the binary-sequence spectrum induced by evaluation at one coordinate. -/
@[stacks 03HY]
def projectionPoint (n : ℕ) : PrimeSpectrum CoordinateRing :=
  PrimeSpectrum.comap (projection n) (IsLocalRing.closedPoint (ZMod 2))

/-- Every prime ideal of the ring of binary sequences is maximal. -/
@[stacks 03HY]
theorem primeIdeal_isMaximal (p : PrimeSpectrum CoordinateRing) :
    p.asIdeal.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨p.isPrime.one_notMem, ?_⟩
  intro J a hpJ ha haJ
  have hmul : a * (1 - a) ∈ p.asIdeal := by
    rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
    exact p.asIdeal.zero_mem
  have hsub : 1 - a ∈ p.asIdeal := (p.isPrime.mem_or_mem hmul).resolve_left ha
  simpa using J.add_mem haJ (hpJ hsub)

/-- The residue field at every point of the binary-sequence spectrum has two elements. -/
@[stacks 03HY]
theorem residueField_natCard_eq_two (p : PrimeSpectrum CoordinateRing) :
    Nat.card p.asIdeal.ResidueField = 2 := by
  letI := primeIdeal_isMaximal p
  have hbinary (z : p.asIdeal.ResidueField) : z = 0 ∨ z = 1 := by
    obtain ⟨a, rfl⟩ := p.asIdeal.algebraMap_residueField_surjective z
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    change algebraMap CoordinateRing p.asIdeal.ResidueField a *
      algebraMap CoordinateRing p.asIdeal.ResidueField a = _
    rw [← map_mul, BooleanRing.mul_self]
  refine Nat.card_eq_two_iff.mpr ⟨0, 1, zero_ne_one, ?_⟩
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact hbinary z

private theorem totallySeparatedSpectrum : TotallySeparatedSpace spectrum := by
  exact totallySeparatedSpace_of_t0_of_basis_clopen
    (PrimeSpectrum.isTopologicalBasis_basic_opens.of_isOpen_of_subset
      (fun _ h ↦ h.isOpen) (by
        rintro _ ⟨a, rfl⟩
        exact PrimeSpectrum.isClopen_iff.mpr
          ⟨a, BooleanRing.isIdempotentElem a, rfl⟩))

/-- The binary-sequence spectrum is totally disconnected. -/
@[stacks 03HY]
theorem totallyDisconnected : TotallyDisconnectedSpace spectrum := by
  letI := totallySeparatedSpectrum
  infer_instance

/-- Total disconnectedness of the binary-sequence spectrum is available canonically. -/
instance instTotallyDisconnectedSpaceSpectrum : TotallyDisconnectedSpace spectrum :=
  totallyDisconnected

private theorem mem_projectionPoint_iff (n : ℕ) (a : CoordinateRing) :
    a ∈ (projectionPoint n).asIdeal ↔ a n = 0 := by
  change a n ∈ IsLocalRing.maximalIdeal (ZMod 2) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- Every coordinate-evaluation point is open in the binary-sequence spectrum. -/
@[stacks 03HY]
theorem projectionPoint_isOpen (n : ℕ) :
    IsOpen ({projectionPoint n} : Set (PrimeSpectrum CoordinateRing)) := by
  classical
  have heq : ({projectionPoint n} : Set (PrimeSpectrum CoordinateRing)) =
      PrimeSpectrum.basicOpen (Pi.single n (1 : ZMod 2) : CoordinateRing) := by
    ext p
    constructor
    · rintro rfl
      change Pi.single n (1 : ZMod 2) ∉ (projectionPoint n).asIdeal
      simp [mem_projectionPoint_iff]
    · intro hp
      apply Eq.symm
      apply PrimeSpectrum.ext
      apply (primeIdeal_isMaximal (projectionPoint n)).eq_of_le p.isPrime.ne_top
      intro a ha
      have han := (mem_projectionPoint_iff n a).mp ha
      have hmul : a * (Pi.single n (1 : ZMod 2) : CoordinateRing) = 0 := by
        funext j
        by_cases hj : j = n
        · subst j
          simp [han]
        · simp [hj]
      exact (p.isPrime.mem_or_mem_of_mul_eq_zero hmul).resolve_right hp
  rw [heq]
  exact (PrimeSpectrum.basicOpen _).isOpen

/-- The binary-sequence spectrum has a closed point which is not open. -/
@[stacks 03HY]
theorem exists_closedPoint_not_open :
    ∃ x : spectrum, IsClosed ({x} : Set spectrum) ∧ ¬ IsOpen ({x} : Set spectrum) := by
  classical
  have hinj : Function.Injective projectionPoint := by
    intro m n hmn
    by_contra hne
    have hmem : Pi.single m (1 : ZMod 2) ∈ (projectionPoint n).asIdeal :=
      (mem_projectionPoint_iff n _).mpr (by simp [Ne.symm hne])
    rw [← hmn] at hmem
    have := (mem_projectionPoint_iff m _).mp hmem
    simpa using this
  by_contra h
  have hopen (x : spectrum) : IsOpen ({x} : Set spectrum) := by
    by_contra hxo
    exact h ⟨x, (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
      (primeIdeal_isMaximal x), hxo⟩
  letI : DiscreteTopology spectrum := discreteTopology_iff_isOpen_singleton.mpr hopen
  letI : Finite spectrum := finite_of_compact_of_discrete
  letI : Finite (PrimeSpectrum CoordinateRing) := (inferInstance : Finite spectrum)
  exact (Set.infinite_range_of_injective hinj) (Set.toFinite _)

/-- Every point of the totally disconnected binary-sequence spectrum is a generic point of an
irreducible component. -/
@[stacks 03HY]
theorem mem_genericPoints (x : spectrum) :
    x ∈ genericPoints spectrum := by
  change closure {x} ∈ irreducibleComponents spectrum
  have hc : IsClosed ({x} : Set spectrum) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr (primeIdeal_isMaximal x)
  rw [hc.closure_eq]
  refine ⟨isIrreducible_singleton, ?_⟩
  intro s hs hxs y hy
  exact hs.isConnected.isPreconnected.subsingleton hy (hxs rfl)

namespace DoubleAlong

/-- The open complement of a closed point in the binary-sequence spectrum. -/
@[stacks 03HY]
def puncturedOpen (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) : spectrum.Opens :=
  ⟨({x} : Set spectrum)ᶜ, hx.isOpen_compl⟩

/-- The underlying set of `puncturedOpen x hx` is the complement of `{x}`. -/
@[stacks 03HY, simp]
theorem coe_puncturedOpen (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) :
    (puncturedOpen x hx : Set spectrum) = ({x} : Set spectrum)ᶜ := rfl

/-- The scheme obtained by gluing two copies of the binary-sequence spectrum along the
complement of a closed point. -/
@[stacks 03HY]
noncomputable def scheme (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) : Scheme :=
  Scheme.doubleAlong (puncturedOpen x hx)

/-- The fold from the doubled binary-sequence spectrum to the original spectrum. -/
@[stacks 03HY]
noncomputable def fold (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) :
    scheme x hx ⟶ spectrum :=
  Scheme.DoubleAlong.fold (puncturedOpen x hx)

/-- The copy of a point in one of the two canonical charts of the doubled spectrum. -/
@[stacks 03HY]
noncomputable def point (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (i : Fin 2) : scheme x hx :=
  Scheme.DoubleAlong.point (puncturedOpen x hx) i x

/-- The two copies of a closed point are distinct when that point is not open. -/
@[stacks 03HY]
theorem point_zero_ne_one (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (hxo : ¬ IsOpen ({x} : Set spectrum)) :
    point x hx 0 ≠ point x hx 1 := by
  exact Scheme.DoubleAlong.point_zero_ne_point_one_of_not_mem
    (puncturedOpen x hx) x (by simp [puncturedOpen])

/-- Folding either canonical copy of a point returns that point. -/
@[stacks 03HY, simp]
theorem fold_point (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) (i : Fin 2) :
    (fold x hx).base (point x hx i) = x := by
  exact Scheme.DoubleAlong.fold_point (puncturedOpen x hx) i x

/-- The fold of the doubled binary-sequence spectrum is quasi-compact. -/
@[stacks 03HY]
theorem fold_quasiCompact (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) :
    QuasiCompact (fold x hx) := by
  constructor
  intro V _ hV
  have heq : (fold x hx) ⁻¹' V =
      ⋃ i : Fin 2, (Scheme.DoubleAlong.chartMap (puncturedOpen x hx) i) '' V := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨i⟩, z, rfl⟩ :=
        (Scheme.DoubleAlong.glueData (puncturedOpen x hx)).ι_jointly_surjective y
      have hz : z ∈ V := by
        change (Scheme.DoubleAlong.fold (puncturedOpen x hx)).base
          (Scheme.DoubleAlong.point (puncturedOpen x hx) i z) ∈ V at hy
        rwa [Scheme.DoubleAlong.fold_point] at hy
      exact Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩
    · intro hy
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
      change (Scheme.DoubleAlong.fold (puncturedOpen x hx)).base
        (Scheme.DoubleAlong.point (puncturedOpen x hx) i z) ∈ V
      rwa [Scheme.DoubleAlong.fold_point]
  rw [heq]
  exact isCompact_iUnion fun i ↦ hV.image
    (Scheme.DoubleAlong.chartMap (puncturedOpen x hx) i).continuous

/-- The fold of the doubled binary-sequence spectrum is of finite type. -/
@[stacks 03HY]
theorem fold_finiteType (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) :
    Scheme.Hom.FiniteType (fold x hx) := by
  refine { toQuasiCompact := fold_quasiCompact x hx, toLocallyOfFiniteType := ?_ }
  apply IsZariskiLocalAtSource.of_iSup_eq_top
    (P := @LocallyOfFiniteType) (fun i : Fin 2 ↦ Scheme.DoubleAlong.chart (puncturedOpen x hx) i)
  · apply top_unique
    rw [← Scheme.DoubleAlong.chart_cover (puncturedOpen x hx)]
    exact sup_le (le_iSup _ 0) (le_iSup _ 1)
  · intro i
    change LocallyOfFiniteType
      ((Scheme.DoubleAlong.chart (puncturedOpen x hx) i).ι ≫
        Scheme.DoubleAlong.fold (puncturedOpen x hx))
    rw [Scheme.DoubleAlong.chart_ι_fold]
    infer_instance

/-- Every point-set fiber of the fold of the doubled spectrum is finite. -/
@[stacks 03HY]
theorem fold_finiteFibers (x : spectrum) (hx : IsClosed ({x} : Set spectrum)) :
    ∀ s : spectrum, ({y : scheme x hx | (fold x hx).base y = s} : Set (scheme x hx)).Finite := by
  intro s
  refine (Set.finite_range fun i : Fin 2 ↦
    Scheme.DoubleAlong.point (puncturedOpen x hx) i s).subset ?_
  intro y hy
  obtain ⟨⟨i⟩, z, rfl⟩ :=
    (Scheme.DoubleAlong.glueData (puncturedOpen x hx)).ι_jointly_surjective y
  have hz : z = s := by
    change (Scheme.DoubleAlong.fold (puncturedOpen x hx)).base
      (Scheme.DoubleAlong.point (puncturedOpen x hx) i z) = s at hy
    rwa [Scheme.DoubleAlong.fold_point] at hy
  subst z
  exact ⟨i, rfl⟩

/-- Doubling a non-open closed point produces a fold which is not quasi-separated. -/
@[stacks 03HY]
theorem fold_not_quasiSeparated (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (hxo : ¬ IsOpen ({x} : Set spectrum)) :
    ¬ QuasiSeparated (fold x hx) := by
  intro h
  letI hsep : TotallySeparatedSpace spectrum := totallySeparatedSpectrum
  let A := puncturedOpen x hx
  letI : QuasiSeparatedSpace (Scheme.doubleAlong A) :=
    @quasiSeparatedSpace_of_quasiSeparated (scheme x hx) spectrum (fold x hx)
      inferInstance h
  let j₀ := Scheme.DoubleAlong.chartMap A 0
  let j₁ := Scheme.DoubleAlong.chartMap A 1
  have heq : Set.range (Limits.equalizer.ι j₀ j₁) = (A : Set spectrum) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (Scheme.DoubleAlong.point_zero_eq_point_one_iff A _).mp
        (congrArg (fun f : Limits.equalizer j₀ j₁ ⟶ scheme x hx ↦ f z)
          (Limits.equalizer.condition j₀ j₁))
    · intro hy
      refine ⟨Limits.equalizer.lift A.ι
        (Scheme.DoubleAlong.overlapMap_eq_secondChart A) ⟨y, hy⟩, ?_⟩
      exact congrArg (fun f : A.toScheme ⟶ spectrum ↦ f ⟨y, hy⟩)
        (Limits.equalizer.lift_ι _ _)
  have hc : IsCompact (A : Set spectrum) := by
    rw [← heq]
    exact isCompact_range (Limits.equalizer.ι j₀ j₁).continuous
  exact hxo (by simpa [A, puncturedOpen] using hc.isClosed.isOpen_compl)

/-- An affine open containing both copies of the doubled point forces that point to be open. -/
private theorem isOpen_singleton_of_affine_neighborhood
    (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (U : (scheme x hx).Opens) (hU : IsAffineOpen U)
    (h₀ : point x hx 0 ∈ U) (h₁ : point x hx 1 ∈ U) :
    IsOpen ({x} : Set spectrum) := by
  letI : IsAffine U.toScheme := hU
  let A := puncturedOpen x hx
  let j₀ : spectrum ⟶ scheme x hx := Scheme.DoubleAlong.chartMap A 0
  let j₁ : spectrum ⟶ scheme x hx := Scheme.DoubleAlong.chartMap A 1
  let W : spectrum.Opens := j₀ ⁻¹ᵁ U ⊓ j₁ ⁻¹ᵁ U
  let f₀ : W.toScheme ⟶ U.toScheme := j₀.resLE U W inf_le_left
  let f₁ : W.toScheme ⟶ U.toScheme := j₁.resLE U W inf_le_right
  let B : spectrum.Opens := W ⊓ A
  let k : B.toScheme ⟶ W.toScheme := spectrum.homOfLE inf_le_left
  let a : B.toScheme ⟶ A.toScheme := spectrum.homOfLE inf_le_right
  have hk : k ≫ f₀ = k ≫ f₁ := by
    apply (cancel_mono U.ι).mp
    calc
      (k ≫ f₀) ≫ U.ι = B.ι ≫ j₀ := by
        change (spectrum.homOfLE inf_le_left ≫ j₀.resLE U W inf_le_left) ≫ U.ι = _
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
      _ = a ≫ (A.ι ≫ j₀) := by
        rw [← Category.assoc, Scheme.homOfLE_ι]
      _ = a ≫ (A.ι ≫ j₁) := congrArg (fun f ↦ a ≫ f)
        (Scheme.DoubleAlong.overlapMap_eq_secondChart A)
      _ = B.ι ≫ j₁ := by
        rw [← Category.assoc, Scheme.homOfLE_ι]
      _ = (k ≫ f₁) ≫ U.ι := by
        symm
        change (spectrum.homOfLE inf_le_left ≫ j₁.resLE U W inf_le_right) ≫ U.ι = _
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have heq : Set.range (Limits.equalizer.ι f₀ f₁) =
      W.ι ⁻¹' (A : Set spectrum) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      have h := congrArg (fun f : Limits.equalizer f₀ f₁ ⟶ U.toScheme ↦ f z)
        (Limits.equalizer.condition f₀ f₁)
      have hj : j₀ (W.ι ((Limits.equalizer.ι f₀ f₁) z)) =
          j₁ (W.ι ((Limits.equalizer.ι f₀ f₁) z)) := by
        calc
          _ = U.ι (f₀ ((Limits.equalizer.ι f₀ f₁) z)) :=
            (congrArg (fun f : W.toScheme ⟶ scheme x hx ↦
              f ((Limits.equalizer.ι f₀ f₁) z))
              (Scheme.Hom.resLE_comp_ι j₀ (e := inf_le_left))).symm
          _ = U.ι (f₁ ((Limits.equalizer.ι f₀ f₁) z)) := congrArg U.ι h
          _ = _ := congrArg (fun f : W.toScheme ⟶ scheme x hx ↦
              f ((Limits.equalizer.ι f₀ f₁) z))
              (Scheme.Hom.resLE_comp_ι j₁ (e := inf_le_right))
      exact (Scheme.DoubleAlong.point_zero_eq_point_one_iff A _).mp hj
    · intro hy
      let z : B.toScheme := ⟨y.1, y.2, hy⟩
      refine ⟨Limits.equalizer.lift k hk z, ?_⟩
      calc
        _ = k z := congrArg (fun f : B.toScheme ⟶ W.toScheme ↦ f z)
          (Limits.equalizer.lift_ι k hk)
        _ = y := by
          dsimp only [k, z]
          rw [Scheme.homOfLE_apply']
          rfl
  have hc : IsClosed (W.ι ⁻¹' (A : Set spectrum)) := by
    rw [← heq]
    exact (Limits.equalizer.ι f₀ f₁).isClosedEmbedding.isClosed_range
  have ho := W.ι.isOpenEmbedding.isOpenMap _ hc.isOpen_compl
  have hxW : x ∈ W := ⟨h₀, h₁⟩
  have himage : W.ι '' (W.ι ⁻¹' (A : Set spectrum))ᶜ = {x} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [A, puncturedOpen] using hy
    · intro hz
      have hzx : z = x := hz
      subst z
      exact ⟨⟨x, hxW⟩, by simp [A, puncturedOpen], rfl⟩
  rwa [himage] at ho

/-- The inverse image of every open neighborhood of the doubled point is nonaffine. -/
@[stacks 03HY]
theorem preimage_not_isAffine (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (hxo : ¬ IsOpen ({x} : Set spectrum)) (V : spectrum.Opens) (hxV : x ∈ V) :
    ¬ IsAffine ((fold x hx) ⁻¹ᵁ V).toScheme := by
  intro h
  apply hxo
  apply isOpen_singleton_of_affine_neighborhood x hx ((fold x hx) ⁻¹ᵁ V) h
  · change (fold x hx).base (point x hx 0) ∈ V
    rwa [fold_point]
  · change (fold x hx).base (point x hx 1) ∈ V
    rwa [fold_point]

/-- No affine source neighborhood of the doubled fiber has finite restriction over an affine
neighborhood of the original point. -/
@[stacks 03HY]
theorem no_finiteRestriction_on_affineFiberNeighborhood
    (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (hxo : ¬ IsOpen ({x} : Set spectrum)) :
    ¬ ∃ (U : (scheme x hx).Opens) (V : spectrum.Opens)
        (_ : IsAffineOpen U) (_ : IsAffineOpen V) (_ : x ∈ V)
        (hUV : U ≤ fold x hx ⁻¹ᵁ V)
        (_ : ∀ y : scheme x hx, (fold x hx).base y = x → y ∈ U),
      IsFinite ((fold x hx).resLE V U hUV) := by
  rintro ⟨U, V, hU, _, _, _, hfiber, _⟩
  exact hxo (isOpen_singleton_of_affine_neighborhood x hx U hU
    (hfiber _ (fold_point x hx 0)) (hfiber _ (fold_point x hx 1)))

/-- The fold is not finite over the inverse image of any affine neighborhood of the doubled
point. -/
@[stacks 03HY]
theorem no_finiteRestriction_over_affineNeighborhood
    (x : spectrum) (hx : IsClosed ({x} : Set spectrum))
    (hxo : ¬ IsOpen ({x} : Set spectrum)) :
    ¬ ∃ (V : spectrum.Opens) (_ : IsAffineOpen V) (_ : x ∈ V),
      IsFinite (fold x hx ∣_ V) := by
  rintro ⟨V, hV, hxV, hf⟩
  letI := hf
  letI : IsAffine V.toScheme := hV
  exact preimage_not_isAffine x hx hxo V hxV
    (isAffine_of_isAffineHom (fold x hx ∣_ V))

end DoubleAlong

end AlgebraicGeometry.BinarySequenceSpectrum
