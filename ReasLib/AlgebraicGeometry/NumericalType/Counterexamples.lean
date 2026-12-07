module

public import ReasLib.AlgebraicGeometry.NumericalType.Minimality
import all ReasLib.AlgebraicGeometry.NumericalType.Minimality
public import ReasLib.AlgebraicGeometry.NumericalType.SpecialFiber
import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.GeometricallyIrreducible
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Field
import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.Proper
import ReasLib.AlgebraicGeometry.Scheme.Normal.Regular
import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stein.Normal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

noncomputable section

universe u

namespace NumericalType.ModelCounterexample

/-- Positivity of the one-element index set used by the first counterexample. -/
private theorem singleNPos : 0 < 1 := by decide

/-- Positivity of the multiplicity in the first counterexample. -/
private theorem singleMultiplicityPos : ∀ _ : Fin 1, 0 < 1 := by decide

/-- Positivity of the weight in the first counterexample. -/
private theorem singleWeightPos : ∀ _ : Fin 1, 0 < 6 := by decide

/-- Symmetry of the zero intersection matrix in the first counterexample. -/
private theorem singleSymmetric : ∀ i j : Fin 1, (0 : ℤ) = 0 := by decide

/-- Off-diagonal nonnegativity of the first counterexample matrix. -/
private theorem singleOffDiagonalNonnegative :
    ∀ i j : Fin 1, i ≠ j → 0 ≤ (0 : ℤ) := by decide

/-- Connectedness of the one-index intersection data. -/
private theorem singleConnected :
    ∀ I : Set (Fin 1), I.Nonempty → I ≠ Set.univ →
      ∃ i ∈ I, ∃ j ∉ I, (0 : ℤ) ≠ 0 := by
  intro I hI hproper
  exact (hproper hI.eq_univ).elim

/-- The multiplicity-weighted row sum for the first counterexample vanishes. -/
private theorem singleRowSumEqZero :
    ∀ i : Fin 1, ∑ _j : Fin 1, (0 : ℤ) * ((1 : ℕ) : ℤ) = 0 := by decide

/-- The weight of the first counterexample divides every matrix entry. -/
private theorem singleWeightDvd :
    ∀ i j : Fin 1, ((6 : ℕ) : ℤ) ∣ (0 : ℤ) := by decide

/-- The explicit one-component numerical type with weight six and genus one. -/
public def single : NumericalType where
  n := 1
  n_pos := singleNPos
  multiplicity := fun _ ↦ 1
  intersection := fun _ _ ↦ 0
  weight := fun _ ↦ 6
  componentGenus := fun _ ↦ 1
  multiplicity_pos := singleMultiplicityPos
  weight_pos := singleWeightPos
  symmetric := singleSymmetric
  offDiagonal_nonnegative := singleOffDiagonalNonnegative
  connected := singleConnected
  rowSum_eq_zero := singleRowSumEqZero
  weight_dvd := singleWeightDvd

/-- The one-component counterexample has exactly one index. -/
public theorem single_n : single.n = 1 := by rfl

/-- The multiplicity of the unique component is one. -/
public theorem single_multiplicity (i : Fin single.n) : single.multiplicity i = 1 := by rfl

/-- Every entry of the first intersection matrix is zero. -/
public theorem single_intersection (i j : Fin single.n) : single.intersection i j = 0 := by rfl

/-- The component weight is six. -/
public theorem single_weight (i : Fin single.n) : single.weight i = 6 := by rfl

/-- The component genus is one. -/
public theorem single_componentGenus (i : Fin single.n) : single.componentGenus i = 1 := by rfl

/-- The first counterexample is minimal. -/
public theorem single_isMinimal : single.IsMinimal := by
  rintro ⟨i, hi⟩
  have h : (1 : ℕ) = 0 := by
    simpa only [single_componentGenus] using hi.genus_eq_zero
  exact Nat.one_ne_zero h

/-- The first counterexample has genus one. -/
public theorem single_genus : single.genus = 1 := by
  norm_num [NumericalType.genus, single_multiplicity, single_weight,
    single_componentGenus, single_intersection]

/-- Positivity of the two-element index set used by the second counterexample. -/
private theorem pairNPos : 0 < 2 := by decide

/-- Positivity of the multiplicities in the second counterexample. -/
private theorem pairMultiplicityPos : ∀ _ : Fin 2, 0 < 1 := by decide

/-- Positivity of the weights in the second counterexample. -/
private theorem pairWeightPos : ∀ _ : Fin 2, 0 < 6 := by decide

/-- Symmetry of the second counterexample matrix. -/
private theorem pairSymmetric : ∀ i j : Fin 2,
    (if i = j then -6 else 6 : ℤ) = if j = i then -6 else 6 := by decide

/-- Off-diagonal nonnegativity of the second counterexample matrix. -/
private theorem pairOffDiagonalNonnegative : ∀ i j : Fin 2, i ≠ j →
    0 ≤ (if i = j then -6 else 6 : ℤ) := by decide

/-- Connectedness of the two-index intersection data. -/
private theorem pairConnected :
    ∀ I : Set (Fin 2), I.Nonempty → I ≠ Set.univ →
      ∃ i ∈ I, ∃ j ∉ I, (if i = j then -6 else 6 : ℤ) ≠ 0 := by
  intro I hI hproper
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem I).mp hproper
  have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
  exact ⟨i, hi, j, hj, by simp [hij]⟩

/-- The multiplicity-weighted row sums for the second counterexample vanish. -/
private theorem pairRowSumEqZero : ∀ i : Fin 2,
    ∑ j : Fin 2, (if i = j then -6 else 6 : ℤ) * ((1 : ℕ) : ℤ) = 0 := by decide

/-- The weight in the second counterexample divides every matrix entry. -/
private theorem pairWeightDvd : ∀ i j : Fin 2,
    ((6 : ℕ) : ℤ) ∣ (if i = j then -6 else 6 : ℤ) := by decide

/-- The explicit two-component numerical type with weights six and component genera one. -/
public def pair : NumericalType where
  n := 2
  n_pos := pairNPos
  multiplicity := fun _ ↦ 1
  intersection := fun i j ↦ if i = j then -6 else 6
  weight := fun _ ↦ 6
  componentGenus := fun _ ↦ 1
  multiplicity_pos := pairMultiplicityPos
  weight_pos := pairWeightPos
  symmetric := pairSymmetric
  offDiagonal_nonnegative := pairOffDiagonalNonnegative
  connected := pairConnected
  rowSum_eq_zero := pairRowSumEqZero
  weight_dvd := pairWeightDvd

/-- The two-component counterexample has exactly two indices. -/
public theorem pair_n : pair.n = 2 := by rfl

/-- Both component multiplicities are one. -/
public theorem pair_multiplicity (i : Fin pair.n) : pair.multiplicity i = 1 := by rfl

/-- The second intersection matrix has diagonal `-6` and off-diagonal `6`. -/
public theorem pair_intersection (i j : Fin pair.n) :
    pair.intersection i j = if i = j then -6 else 6 := by rfl

/-- Both component weights are six. -/
public theorem pair_weight (i : Fin pair.n) : pair.weight i = 6 := by rfl

/-- Both component genera are one. -/
public theorem pair_componentGenus (i : Fin pair.n) : pair.componentGenus i = 1 := by rfl

/-- The second counterexample is minimal. -/
public theorem pair_isMinimal : pair.IsMinimal := by
  rintro ⟨i, hi⟩
  have h : (1 : ℕ) = 0 := by
    simpa only [pair_componentGenus] using hi.genus_eq_zero
  exact Nat.one_ne_zero h

/-- The second counterexample has genus seven. -/
public theorem pair_genus : pair.genus = 7 := by
  norm_num [NumericalType.genus, pair_multiplicity, pair_weight,
    pair_componentGenus, pair_intersection, pair_n]

open AlgebraicGeometry.Scheme.Hom
open scoped nonZeroDivisors

/-- A finite purely inseparable extension cannot have degree six, in any characteristic. -/
private theorem purelyInseparable_finrank_ne_six
    (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsPurelyInseparable k L] : Module.finrank k L ≠ 6 := by
  intro h6
  obtain ⟨q, hq⟩ := ExpChar.exists k
  letI : ExpChar k q := hq
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow k L q
  rcases expChar_is_prime_or_one k q with hp | rfl
  · have h2 : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow (by rw [← hn, h6]; decide)
    have h3 : 3 ∣ q := (by decide : Nat.Prime 3).dvd_of_dvd_pow
      (by rw [← hn, h6]; decide)
    rcases (Nat.dvd_prime hp).mp h2 with h | h
    · norm_num at h
    · norm_num [← h] at h3
  · norm_num [h6] at hn

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A surjective closed immersion stays a homeomorphism after every field base change. -/
private theorem geometricallyConnected_of_surjective_closedImmersion
    {Y Z S : Scheme.{u}} (i : Y ⟶ Z) (g : Z ⟶ S)
    [IsClosedImmersion i] [Surjective i] [GeometricallyConnected g] :
    GeometricallyConnected (i ≫ g) := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := fun W : Scheme.{u} => ConnectedSpace W) (f := i ≫ g)).mpr
  intro L _ z
  let p := pullback.snd i (pullback.fst g z)
  have hp : IsHomeomorph p :=
    (isHomeomorph_iff_isEmbedding_surjective).2
      ⟨p.isClosedEmbedding.isEmbedding, p.surjective⟩
  letI : ConnectedSpace (pullback g z : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace z _ _ (.of_hasPullback _ _)
  have hY : ConnectedSpace (pullback i (pullback.fst g z) : Scheme.{u}) :=
    (IsHomeomorph.homeomorph _ hp).connectedSpace_iff.mpr inferInstance
  exact (pullbackRightPullbackFstIso g z i).hom.homeomorph.connectedSpace_iff.mp hY

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The normal-base Stein criterion applies to a geometrically integral fraction-field fibre. -/
private theorem model_geometricallyConnected
    (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Flat f] [IsProper f] [IsReduced X]
    (hgeom : GeometricallyIntegral (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    GeometricallyConnected f := by
  let p : PrimeSpectrum R := ⊥
  letI : IsFractionRing R p.asIdeal.ResidueField := by
    simpa only [p, PrimeSpectrum.asIdeal_bot] using
      (inferInstance : IsFractionRing R (⊥ : Ideal R).ResidueField)
  let e := IsLocalization.algEquiv R⁰ p.asIdeal.ResidueField K
  let a : (Spec (CommRingCat.of R)).residueField p ≅ CommRingCat.of K :=
    Scheme.Spec.residueFieldIso (CommRingCat.of R) p ≪≫ e.toRingEquiv.toCommRingCatIso
  have ha : Spec.map a.hom ≫ (Spec (CommRingCat.of R)).fromSpecResidueField p =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    rw [← Spec.map_comp_assoc]
    simp only [a, Iso.trans_hom, Iso.inv_hom_id_assoc]
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact e.commutes r
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let t : pullback f j ⟶ f.fiber p :=
    pullback.lift (pullback.fst f j) (pullback.snd f j ≫ Spec.map a.hom)
      (by rw [Category.assoc, ha]; exact pullback.condition)
  have ht : IsPullback t (pullback.snd f j) (f.fiberToSpecResidueField p)
      (Spec.map a.hom) := by
    apply IsPullback.of_right (v₁₃ := f)
      (h₁₂ := f.fiberι p) (h₂₂ := (Spec (CommRingCat.of R)).fromSpecResidueField p)
    · simpa only [t, Scheme.Hom.fiberι, pullback.lift_fst, ha] using (IsPullback.of_hasPullback f j)
    · exact pullback.lift_snd _ _ _
    · exact IsPullback.of_hasPullback _ _
  letI : IsIso t := ht.isIso_fst_of_isIso
  have hcan : GeometricallyIntegral (f.fiberToSpecResidueField p) := by
    apply (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral t _).mp
    rw [ht.w]
    exact (MorphismProperty.cancel_right_of_respectsIso @GeometricallyIntegral _
      (Spec.map a.hom)).mpr hgeom
  have hcan' : GeometricallyIntegral
      (f.fiberToSpecResidueField (genericPoint (Spec (CommRingCat.of R)))) := by
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of R)]
    exact hcan
  letI := hcan'
  letI : IsProper (f.fiberToSpecResidueField (genericPoint (Spec (CommRingCat.of R)))) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    infer_instance
  apply geometricallyConnected_of_genericFiberGlobalSections f
  · intro x
    letI : IsNormalRing (Localization.AtPrime x.asIdeal) := inferInstance
    exact IsNormalRing.of_ringEquiv
      (AlgebraicGeometry.Spec.stalkIso (CommRingCat.of R) x).symm.commRingCatIsoToRingEquiv
  · intro x hx
    obtain ⟨y, hy, hfy⟩ := Flat.generalizingMap f (genericPoint_specializes (f x))
    have hxy : x ⤳ y := specializes_iff_closure_subset.mpr
      (hx.2 isIrreducible_singleton.closure hy.closure_subset)
    have hyx : y = x := (hy.antisymm hxy).eq
    simpa only [hyx] using hfy
  · exact globalSectionsAlgebraMapBijectiveOfGeometricallyIntegral _


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The one-component numerical type cannot arise from a model with the stated generic fibre. -/
public theorem single_not_isSpecialFiberType
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1) :
    ¬ NumericalType.IsSpecialFiberType single R K f h_generic := by
  classical
  intro hT
  obtain ⟨e, hm, hw, hg, ha⟩ := hT
  let Y := f.fiber (IsLocalRing.closedPoint R)
  let zero : Fin NumericalType.ModelCounterexample.single.n :=
    ⟨0, by rw [NumericalType.ModelCounterexample.single_n]; decide⟩
  let z := e zero
  let i := Y.irreducibleComponentSubschemeι z
  let g := i ≫ f.fiberToSpecResidueField (IsLocalRing.closedPoint R)
  let κ := (Spec (CommRingCat.of R)).residueField (IsLocalRing.closedPoint R)
  letI : Subsingleton (Fin NumericalType.ModelCounterexample.single.n) := by
    rw [NumericalType.ModelCounterexample.single_n]
    infer_instance
  letI : Subsingleton (irreducibleComponents Y) := e.symm.injective.subsingleton
  letI : Surjective i := by
    constructor
    intro y
    change y ∈ Set.range i
    rw [Scheme.IdealSheafData.range_vanishingIdeal_subschemeι]
    have heq : (⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩ :
        irreducibleComponents Y) = z := Subsingleton.elim _ _
    change y ∈ (z : Set Y)
    rw [← congrArg Subtype.val heq]
    exact mem_irreducibleComponent
  letI : IsReduced X := Scheme.isReduced_of_isNormal (Scheme.Regular.isNormal inferInstance)
  letI : GeometricallyConnected f := model_geometricallyConnected R K f h_generic.2.1
  letI : GeometricallyConnected g :=
    geometricallyConnected_of_surjective_closedImmersion i _
  letI : IsIntegral (Y.irreducibleComponentSubscheme z) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  letI : IsProper g := by
    dsimp [g, i, Y]
    infer_instance
  letI : UniversallyClosed g := by
    dsimp [g, i, Y]
    infer_instance
  letI : Field (globalSectionsAlg g) := globalSectionsField g
  letI : Algebra κ (globalSectionsAlg g) := globalSectionsAlgebra g
  have h6 : Module.finrank κ (globalSectionsAlg g) = 6 := by
    have h6' : Module.finrank κ
        ((CommAlgCat.forgetToModule κ).obj (globalSectionsAlg g)) = 6 := by
      simpa only [NumericalType.ModelCounterexample.single_weight] using (hw zero).symm
    let E : ((CommAlgCat.forgetToModule κ).obj (globalSectionsAlg g)) ≃ₗ[κ]
        globalSectionsAlg g :=
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact E.finrank_eq.symm.trans h6'
  letI : FiniteDimensional κ (globalSectionsAlg g) :=
    Module.finite_of_finrank_pos (by rw [h6]; decide)
  have hsep : separableClosure κ (globalSectionsAlg g) = ⊥ :=
    (FieldExtension.GeometricallyIrreducible.iff_separableClosure_eq_bot
      (k := κ) (K := globalSectionsAlg g)).mp (by
      change GeometricallyIrreducible (globalSectionsSpecMap g)
      infer_instance)
  letI : IsPurelyInseparable κ (globalSectionsAlg g) := separableClosure.eq_bot_iff.mp hsep
  apply purelyInseparable_finrank_ne_six κ (globalSectionsAlg g)
  exact h6


/-- The two-component numerical type cannot arise from a model with the stated generic fibre. -/
public theorem pair_not_isSpecialFiberType
    (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1) :
    ¬ NumericalType.IsSpecialFiberType pair R K f h_generic := sorry

end NumericalType.ModelCounterexample

namespace NumericalType

/-- There exists a numerical type of negative genus. -/
public theorem exists_negativeGenus : ∃ T : NumericalType, T.genus < 0 := by
  refine ⟨{ ModelCounterexample.single with componentGenus := fun _ ↦ 0 }, ?_⟩
  norm_num [NumericalType.genus, ModelCounterexample.single_multiplicity,
    ModelCounterexample.single_weight, ModelCounterexample.single_intersection,
    ModelCounterexample.single_n]

/-- A numerical type of negative genus cannot arise from a model with the stated generic fibre. -/
public theorem negativeGenus_not_isSpecialFiberType
    (T : NumericalType) (R K : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    [Scheme.Hom.FiniteType f] [IsProper f] [Scheme.Regular X]
    (h_generic : Smooth (pullback.snd f
      (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      GeometricallyIntegral (pullback.snd f
        (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ∧
      topologicalKrullDim (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme) = 1)
    (hgenus : T.genus < 0) :
    ¬ T.IsSpecialFiberType R K f h_generic := by
  intro hT
  exact (not_lt_of_ge (genus_nonneg_of_isSpecialFiberType T R K f h_generic hT)) hgenus

end NumericalType
