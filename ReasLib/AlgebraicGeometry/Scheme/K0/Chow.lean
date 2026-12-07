module

public import ReasLib.AlgebraicGeometry.LocalizedChern.TotalCap
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.ChernCharacter

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

open AlgebraicGeometry.ChowGroup AlgebraicGeometry.Scheme.K0WithSupport

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {Y : Over S} [LocallyOfFiniteType Y.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ Y.left) [IsClosedImmersion i] [LocallyOfFiniteType (i ≫ Y.hom)]
variable [Scheme.Regular Y.left] [CompactSpace Y.left]

/-- The composition `ℱ ↦ ℱ[0]`, then `ch(Z ⟶ Y, -)`, then `c ↦ c ∩ [Y]`, as a map
`K₀'(Z) → CH_*(Z) ⊗ ℚ`. -/
noncomputable def toRationalChow
    (hqc : ∀ C : irreducibleComponents Y.left, IsCompact (C : Set Y.left))
    (classes : ChernClass.Theory δ Y.hom)
    (hfin :
      ∀ a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i),
        {p : ℕ |
            chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a) p ≠ 0}.Finite) :
    @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i) →+
      rationalChow δ (Over.mk (i ≫ Y.hom)) where
  toFun a :=
    capRationalCompletion δ i
      (chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a))
      (hfin a).toFinset
  map_zero' := by
    classical
    simp [map_zero, capRationalCompletion]
  map_add' := by
    classical
    intro a b
    let ch := (chernCharacterWithTheory δ i hqc classes).comp (toK0WithSupport i)
    have extend (x : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i))
        (t : Finset ℕ) (ht : (hfin x).toFinset ⊆ t) :
        capRationalCompletion δ i (ch x) (hfin x).toFinset =
          capRationalCompletion δ i (ch x) t := by
      unfold capRationalCompletion
      apply Finset.sum_subset ht
      intro p hpt hpx
      have hp : ch x p = 0 := by
        by_contra hp
        exact hpx ((hfin x).mem_toFinset.mpr hp)
      apply Finset.sum_eq_zero
      intro n hn
      rw [hp, map_zero, map_zero]
      exact rfl
    let t := (hfin a).toFinset ∪ (hfin b).toFinset
    have ha : (hfin a).toFinset ⊆ t := Finset.subset_union_left
    have hb : (hfin b).toFinset ⊆ t := Finset.subset_union_right
    have hab : (hfin (a + b)).toFinset ⊆ t := by
      intro p hp
      by_contra h
      have hpa : ch a p = 0 := by
        by_contra hpa
        exact h (ha ((hfin a).mem_toFinset.mpr hpa))
      have hpb : ch b p = 0 := by
        by_contra hpb
        exact h (hb ((hfin b).mem_toFinset.mpr hpb))
      have hpab : ch (a + b) p ≠ 0 := (hfin (a + b)).mem_toFinset.mp hp
      exact hpab (by simp [map_add, hpa, hpb])
    change capRationalCompletion δ i (ch (a + b)) (hfin (a + b)).toFinset =
      capRationalCompletion δ i (ch a) (hfin a).toFinset +
        capRationalCompletion δ i (ch b) (hfin b).toFinset
    rw [extend (a + b) t hab, extend a t ha, extend b t hb]
    simp only [capRationalCompletion, map_add, Pi.add_apply]
    refine Eq.trans ?_ Finset.sum_add_distrib
    refine Finset.sum_congr rfl ?_
    intro p hp
    exact Finset.sum_add_distrib

/-- `toRationalChow` evaluates as the finite-support cap of the localized Chern
character of `ℱ[0]`. -/
theorem toRationalChow_apply
    (hqc : ∀ C : irreducibleComponents Y.left, IsCompact (C : Set Y.left))
    (classes : ChernClass.Theory δ Y.hom)
    (hfin :
      ∀ a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i),
        {p : ℕ |
            chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a) p ≠ 0}.Finite)
    (a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i)) :
    toRationalChow δ i hqc classes hfin a =
      capRationalCompletion δ i
        (chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a))
        (hfin a).toFinset :=
  rfl

/-- The `ℚ`-linear extension `K₀'(Z) ⊗ ℚ → CH_*(Z) ⊗ ℚ` of `toRationalChow`. -/
noncomputable def toRationalChow_tensorQ
    (hqc : ∀ C : irreducibleComponents Y.left, IsCompact (C : Set Y.left))
    (classes : ChernClass.Theory δ Y.hom)
    (hfin :
      ∀ a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i),
        {p : ℕ |
            chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a) p ≠ 0}.Finite) :
    TensorProduct ℤ (@K0' Z (LocallyOfFiniteType.isLocallyNoetherian i)) ℚ →+
      rationalChow δ (Over.mk (i ≫ Y.hom)) :=
  TensorProduct.liftAddHom
    { toFun := fun a =>
        { toFun := fun q =>
            smulRationalChow δ (Over.mk (i ≫ Y.hom)) q
              (toRationalChow δ i hqc classes hfin a)
          map_zero' := by
            induction toRationalChow δ i hqc classes hfin a using TensorProduct.induction_on with
            | zero => simp
            | tmul x q => simp [smulRationalChow]
            | add x y hx hy => simpa only [map_add, hx, hy, add_zero]
          map_add' := by
            intro q r
            induction toRationalChow δ i hqc classes hfin a using TensorProduct.induction_on with
            | zero => simp
            | tmul x t => simp [smulRationalChow, add_mul, TensorProduct.tmul_add]
            | add x y hx hy => simpa only [map_add, hx, hy] using
                (add_add_add_comm
                  (smulRationalChow δ (Over.mk (i ≫ Y.hom)) q x)
                  (smulRationalChow δ (Over.mk (i ≫ Y.hom)) r x)
                  (smulRationalChow δ (Over.mk (i ≫ Y.hom)) q y)
                  (smulRationalChow δ (Over.mk (i ≫ Y.hom)) r y)) }
      map_zero' := by
        ext q
        change smulRationalChow δ (Over.mk (i ≫ Y.hom)) q
          (toRationalChow δ i hqc classes hfin 0) = 0
        simp
      map_add' := by
        intro a b
        ext q
        change smulRationalChow δ (Over.mk (i ≫ Y.hom)) q
          (toRationalChow δ i hqc classes hfin (a + b)) = _
        simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk] }
    (by
      intro r a q
      simp only [map_zsmul]
      rfl)

/-- On a pure tensor, `toRationalChow_tensorQ` scales `toRationalChow`. -/
theorem toRationalChow_tensorQ_tmul
    (hqc : ∀ C : irreducibleComponents Y.left, IsCompact (C : Set Y.left))
    (classes : ChernClass.Theory δ Y.hom)
    (hfin :
      ∀ a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i),
        {p : ℕ |
            chernCharacterWithTheory δ i hqc classes (toK0WithSupport i a) p ≠ 0}.Finite)
    (a : @K0' Z (LocallyOfFiniteType.isLocallyNoetherian i)) (q : ℚ) :
    toRationalChow_tensorQ δ i hqc classes hfin (a ⊗ₜ[ℤ] q) =
      smulRationalChow δ (Over.mk (i ≫ Y.hom)) q
        (toRationalChow δ i hqc classes hfin a) :=
  rfl

/-- The rational coherent K-theory comparison obtained from degree-zero realization,
the canonical localized Chern character, and cap against the ambient fundamental class. -/
noncomputable def canonicalToRationalChow_tensorQ
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (i : X ⟶ Y) [IsClosedImmersion i.left] [Scheme.Regular Y.left]
    [CompactSpace Y.left] :
    TensorProduct ℤ (@K0' X.left (LocallyOfFiniteType.isLocallyNoetherian X.hom)) ℚ →+
      rationalChow δ X :=
  let hqc : ∀ C : irreducibleComponents Y.left, IsCompact (C : Set Y.left) :=
    fun C ↦ (isClosed_of_mem_irreducibleComponents C.val C.property).isCompact
  let classes := ChernClass.Theory.canonical δ Y.hom
  (rationalChow.congrHom δ (i.left ≫ Y.hom) (Over.w i)).toAddMonoidHom.comp
    (toRationalChow_tensorQ δ i.left hqc classes
      (fun a ↦ chernCharacterWithTheory_finiteSupport δ i.left hqc classes
        inferInstance (toK0WithSupport i.left a)))

/-- A closed immersion into a regular quasi-compact scheme gives a bijective rational
comparison from coherent K-theory to total Chow homology via the canonical Chern character. -/
theorem toRationalChow_bijective
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (i : X ⟶ Y) [IsClosedImmersion i.left] [Scheme.Regular Y.left]
    [CompactSpace Y.left] :
    Function.Bijective (canonicalToRationalChow_tensorQ δ i) :=
  sorry

end AlgebraicGeometry.Scheme.K0'
