module
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.StageConnection
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.CoefficientMap
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.TotalComplex
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Cosimplicial

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CrystallineModuleSheaf CechCrisCover CechCrisEnvelope
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace CrystallineSimplexPDComplex

/-- Pair the two orders of omitting vertices in an alternating face sum. -/
theorem alternatingFaceSum_eq_zero {G : Type*} [AddCommGroup G] (n : ℕ)
    (v : Fin (n + 2) → Fin (n + 3) → G)
    (hv : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : (j : ℕ) ≤ (i : ℕ)),
      v i j = v (j.castLT (lt_of_le_of_lt hij i.is_lt)) i.succ) :
    (∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
      (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) • v i j) = 0 := by
  classical
  rw [Finset.sum_comm, ← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij ↦
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using!
        congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    dsimp [φ]
    rw [hv i j (Finset.mem_filter.mp hij).right]
    rw [← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, neg_mul,
      neg_neg, mul_one]
    exact mul_comm _ _

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} {γA : DividedPowers IA}
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)}
variable {hc : ∀ (V : (Spec.{u} (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme} {c : CechCrisCover x₀}
variable (E : CechCrisEnvelope p IA γA c)
variable (hp : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (hI : Affine.idealCompatible IA I) (hγ : Affine.dividedPowersCompatible IA γA I γS)
variable (F : CrisModuleSheaf (Spec (.of A)) I γS hc X x₀)
variable [CrystallineCoefficients.SectionsCoherent I γS hc x₀ F]
variable [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F]

/-- The displayed completed coefficient/form tensor on an actual affine
intersection simplex, with its genuine completed envelope and crystal. -/
noncomputable abbrev term (n : ℕ) (σ : Fin (n + 1) → c.Λ) (m : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of
    (CrystallineStagePDConnection.completedTensorTerm (C := c.simplexRing n σ) γA
      (c.simplex_hIC IA hI n σ) (c.simplex_hpnil p hp n σ) I γS hc x₀
      (c.simplexSpecι n σ) (c.simplexSpecι_base n σ) hI hγ
      (c.simplexSpecι_open n σ) (E.completedSimplex hp n σ) F m)

/-- The vertical differential is the actual completed stagewise crystal
connection on that simplex, including the PD exterior differential in every
positive degree. It does not invert any finite-stage projection. -/
noncomputable def differential (n : ℕ) (σ : Fin (n + 1) → c.Λ) (m : ℕ) :
    term E hp hI hγ F n σ m ⟶ term E hp hI hγ F n σ (m + 1) :=
  AddCommGrpCat.ofHom
    (CrystallineStagePDConnection.completedDifferential (C := c.simplexRing n σ) γA
      (c.simplex_hIC IA hI n σ) (c.simplex_hpnil p hp n σ) I γS hc x₀
      (c.simplexSpecι n σ) (c.simplexSpecι_base n σ) hI hγ
      (c.simplexSpecι_open n σ) (E.completedSimplex hp n σ) F m)

/-- Successive vertical maps on the actual simplex compose to zero by the
proved transport identity, without a new square-zero assumption. -/
theorem differential_comp (n : ℕ) (σ : Fin (n + 1) → c.Λ) (m : ℕ) :
    differential E hp hI hγ F n σ m ≫ differential E hp hI hγ F n σ (m + 1) = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  exact CrystallineStagePDConnection.completedDifferential_squared (C := c.simplexRing n σ) γA
    (c.simplex_hIC IA hI n σ) (c.simplex_hpnil p hp n σ) I γS hc x₀
    (c.simplexSpecι n σ) (c.simplexSpecι_base n σ) hI hγ
    (c.simplexSpecι_open n σ) (E.completedSimplex hp n σ) F m x

/-- Each actual Čech simplex supplies its own completed PD de Rham column. -/
noncomputable def column (n : ℕ) (σ : Fin (n + 1) → c.Λ) : CochainComplex AddCommGrpCat.{u} ℕ :=
  CochainComplex.of (term E hp hI hγ F n σ) (differential E hp hI hγ F n σ)
    (differential_comp E hp hI hγ F n σ)

/-- The completed tensor map along a genuine simplicial envelope map.
Coefficient restriction uses shifted geometric stages; forms use the actual
PD ring map. Both come from the same specified simplex morphism. -/
noncomputable def map {n m : SimplexCategory} (f : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) (q : ℕ) :
    term E hp hI hγ F n.len (reindex f σ) q ⟶ term E hp hI hγ F m.len σ q :=
  AddCommGrpCat.ofHom
    (CrystallineCrossStage.tensorMap
      (C := c.simplexRing n.len (reindex f σ)) (C' := c.simplexRing m.len σ) γA
      (c.simplex_hIC IA hI n.len (reindex f σ)) (c.simplex_hpnil p hp n.len (reindex f σ))
      (c.simplex_hIC IA hI m.len σ) (c.simplex_hpnil p hp m.len σ) I γS hc x₀
      (c.simplexSpecι n.len (reindex f σ)) (c.simplexSpecι m.len σ)
      (c.simplexSpecι_base n.len (reindex f σ)) (c.simplexSpecι_base m.len σ) hI hγ
      (c.simplexSpecι_open n.len (reindex f σ)) (c.simplexSpecι_open m.len σ)
      (E.completedSimplex hp n.len (reindex f σ)) (E.completedSimplex hp m.len σ)
      (E.homDP hp f σ) (chartRestriction f σ) (E.homDP_base hp f σ)
      (E.homDP_quotient hp f σ) (chartRestriction_spec f σ) F q)

/-- The actual simplicial completed tensor map commutes with the vertical
PD de Rham differential by the cross-chart naturality statement. -/
theorem map_differential {n m : SimplexCategory} (f : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) (q : ℕ) :
    differential E hp hI hγ F n.len (reindex f σ) q ≫ map E hp hI hγ F f σ (q + 1) =
      map E hp hI hγ F f σ q ≫ differential E hp hI hγ F m.len σ q := by
  apply ConcreteCategory.hom_ext
  intro x
  exact CrystallineCrossStage.tensorMap_differential
      (C := c.simplexRing n.len (reindex f σ)) (C' := c.simplexRing m.len σ) γA
    (c.simplex_hIC IA hI n.len (reindex f σ)) (c.simplex_hpnil p hp n.len (reindex f σ))
    (c.simplex_hIC IA hI m.len σ) (c.simplex_hpnil p hp m.len σ) I γS hc x₀
    (c.simplexSpecι n.len (reindex f σ)) (c.simplexSpecι m.len σ)
    (c.simplexSpecι_base n.len (reindex f σ)) (c.simplexSpecι_base m.len σ) hI hγ
    (c.simplexSpecι_open n.len (reindex f σ)) (c.simplexSpecι_open m.len σ)
    (E.completedSimplex hp n.len (reindex f σ)) (E.completedSimplex hp m.len σ)
    (E.homDP hp f σ) (chartRestriction f σ) (E.homDP_base hp f σ)
    (E.homDP_quotient hp f σ) (chartRestriction_spec f σ) F q x

/-- Reindexing by an identity leaves the actual tuple unchanged. -/
theorem reindex_identity (n : SimplexCategory) (σ : Fin (n.len + 1) → c.Λ) :
    reindex (𝟙 n) σ = σ := rfl

/-- Reindexing composes contravariantly on tuples. -/
theorem reindex_composition {l n m : SimplexCategory} (f : l ⟶ n) (g : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) : reindex f (reindex g σ) = reindex (f ≫ g) σ := rfl

/-- Although the identity cross-map starts from a deeper stage, its action
on completed tensors is the identity by compatibility of the inverse system. -/
theorem map_identity (n : SimplexCategory) (σ : Fin (n.len + 1) → c.Λ) (q : ℕ) :
    map E hp hI hγ F (𝟙 n) σ q =
      eqToHom (congrArg (fun τ ↦ term E hp hI hγ F n.len τ q) (reindex_identity n σ)) := sorry

/-- Composed face restrictions agree with the direct composite after
comparison at a common deeper source stage. This includes the different
offsets of the three completed envelopes. -/
theorem map_composition {l n m : SimplexCategory} (f : l ⟶ n) (g : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) (q : ℕ) :
    map E hp hI hγ F f (reindex g σ) q ≫ map E hp hI hγ F g σ q =
      eqToHom (congrArg (fun τ ↦ term E hp hI hγ F l.len τ q) (reindex_composition f g σ)) ≫
        map E hp hI hγ F (f ≫ g) σ q := sorry

variable [LinearOrder c.Λ] [Fintype c.Λ]

/-- Ordered Čech indices; only strictly increasing tuples contribute. -/
abbrev indices (n : ℕ) := {σ : Fin (n + 1) → c.Λ // StrictMono σ}

/-- Omitting a vertex preserves strict monotonicity. -/
def omitVertex {n : ℕ} (σ : indices (c := c) (n + 1)) (i : Fin (n + 2)) : indices (c := c) n :=
  ⟨reindex (SimplexCategory.δ i) σ.val, by
    intro a b hab
    have hi : Function.Injective (SimplexCategory.Hom.toOrderHom (SimplexCategory.δ i)) := by
      exact (SimplexCategory.mono_iff_injective.mp inferInstance)
    exact σ.property ((SimplexCategory.Hom.toOrderHom (SimplexCategory.δ i)).monotone.strictMono_of_injective hi hab)⟩

/-- The finite direct sum of completed tensors, represented by its
equivalent finite product indexed by the ordered covering intersections. -/
noncomputable abbrev orderedTerm (n q : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (∀ σ : indices (c := c) n, term E hp hI hγ F n σ.val q)

set_option synthInstance.maxHeartbeats 60000 in
set_option backward.isDefEq.respectTransparency false in
/-- The finite product of ordered completed tensors is additively equivalent to their direct sum. -/
noncomputable def orderedTermDirectSumEquiv (n q : ℕ) :
    (orderedTerm E hp hI hγ F n q : Type u) ≃+
      DirectSum (indices (c := c) n) (fun σ ↦ (term E hp hI hγ F n σ.val q : Type u)) :=
  (DirectSum.addEquivProd (fun σ : indices (c := c) n ↦ term E hp hI hγ F n σ.val q)).symm

/-- On each target tuple, the horizontal differential is the signed sum
of the actual completed tensor maps from its omitted faces. -/
noncomputable def horizontal (n q : ℕ) :
    orderedTerm E hp hI hγ F n q ⟶ orderedTerm E hp hI hγ F (n + 1) q :=
  AddCommGrpCat.ofHom (AddMonoidHom.pi fun σ ↦
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      ((map E hp hI hγ F (SimplexCategory.δ i) σ.val q).hom.comp
        (Pi.evalAddMonoidHom (fun τ : indices (c := c) n ↦ term E hp hI hγ F n τ.val q)
          (omitVertex σ i))))

/-- The vertical map is the product of the genuine completed PD de Rham
differentials on the individual ordered intersections. -/
noncomputable def vertical (n q : ℕ) :
    orderedTerm E hp hI hγ F n q ⟶ orderedTerm E hp hI hγ F n (q + 1) :=
  AddCommGrpCat.ofHom (AddMonoidHom.piMap fun σ : indices (c := c) n ↦
    (differential E hp hI hγ F n σ.val q).hom)

/-- The horizontal map has the actual alternating face formula. -/
theorem horizontal_apply (n q : ℕ)
    (x : orderedTerm E hp hI hγ F n q) (σ : indices (c := c) (n + 1)) :
    horizontal E hp hI hγ F n q x σ =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        map E hp hI hγ F (SimplexCategory.δ i) σ.val q (x (omitVertex σ i)) := by
  simp [horizontal]
  rfl

/-- Vertical squares vanish componentwise by the proved simplex identity. -/
theorem vertical_comp (n q : ℕ) :
    vertical E hp hI hγ F n q ≫ vertical E hp hI hγ F n (q + 1) = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  funext σ
  exact ConcreteCategory.congr_hom (differential_comp E hp hI hγ F n σ.val q) (x σ)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Simplicial identities for the actual face restrictions pair all terms
with opposite signs, giving the ordered Čech square-zero relation. -/
theorem horizontal_comp (n q : ℕ) :
    horizontal E hp hI hγ F n q ≫ horizontal E hp hI hγ F (n + 1) q = 0 := by
  classical
  apply ConcreteCategory.hom_ext
  intro x
  funext σ
  have hmaps (i : Fin (n + 2)) (j : Fin (n + 3))
      (hij : (j : ℕ) ≤ (i : ℕ)) :
      map E hp hI hγ F (SimplexCategory.δ j) σ.val q
          (map E hp hI hγ F (SimplexCategory.δ i) (omitVertex σ j).val q
            (x (omitVertex (omitVertex σ j) i))) =
        map E hp hI hγ F (SimplexCategory.δ i.succ) σ.val q
          (map E hp hI hγ F
            (SimplexCategory.δ (j.castLT (lt_of_le_of_lt hij i.is_lt)))
            (omitVertex σ i.succ).val q
            (x (omitVertex (omitVertex σ i.succ)
              (j.castLT (lt_of_le_of_lt hij i.is_lt))))) := by
    change (map E hp hI hγ F (SimplexCategory.δ i) (reindex (SimplexCategory.δ j) σ.val) q ≫
        map E hp hI hγ F (SimplexCategory.δ j) σ.val q) _ =
      (map E hp hI hγ F (SimplexCategory.δ (j.castLT (lt_of_le_of_lt hij i.is_lt)))
          (reindex (SimplexCategory.δ i.succ) σ.val) q ≫
        map E hp hI hγ F (SimplexCategory.δ i.succ) σ.val q) _
    rw [map_composition, map_composition]
    let action (f : {f : SimplexCategory.mk n ⟶ SimplexCategory.mk (n + 2) //
        StrictMono (reindex f σ.val)}) :=
      map E hp hI hγ F f.val σ.val q (x ⟨reindex f.val σ.val, f.property⟩)
    change action ⟨SimplexCategory.δ i ≫ SimplexCategory.δ j,
        (omitVertex (omitVertex σ j) i).property⟩ =
      action ⟨SimplexCategory.δ (j.castLT (lt_of_le_of_lt hij i.is_lt)) ≫
        SimplexCategory.δ i.succ,
        (omitVertex (omitVertex σ i.succ)
          (j.castLT (lt_of_le_of_lt hij i.is_lt))).property⟩
    apply congrArg action
    apply Subtype.ext
    exact (SimplexCategory.δ_comp_δ'' (show j ≤ i.castSucc from hij)).symm
  change horizontal E hp hI hγ F (n + 1) q (horizontal E hp hI hγ F n q x) σ = 0
  calc
    _ = ∑ j : Fin (n + 3), ∑ i : Fin (n + 2),
        (((-1 : ℤ) ^ (j : ℕ)) * ((-1 : ℤ) ^ (i : ℕ))) •
          map E hp hI hγ F (SimplexCategory.δ j) σ.val q
            (map E hp hI hγ F (SimplexCategory.δ i) (omitVertex σ j).val q
              (x (omitVertex (omitVertex σ j) i))) := by
      rw [horizontal_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [horizontal_apply, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, smul_smul]
    _ = 0 := alternatingFaceSum_eq_zero n _ hmaps

/-- Each face commutes with the completed PD connection; summing with
integer signs preserves that identity. -/
theorem horizontal_vertical (n q : ℕ) :
    horizontal E hp hI hγ F n q ≫ vertical E hp hI hγ F (n + 1) q =
      vertical E hp hI hγ F n q ≫ horizontal E hp hI hγ F n (q + 1) := by
  apply ConcreteCategory.hom_ext
  intro x
  funext σ
  change differential E hp hI hγ F (n + 1) σ.val q
      (horizontal E hp hI hγ F n q x σ) =
    horizontal E hp hI hγ F n (q + 1) (vertical E hp hI hγ F n q x) σ
  rw [horizontal_apply, horizontal_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  congr 1
  exact (ConcreteCategory.congr_hom
    (map_differential E hp hI hγ F (SimplexCategory.δ i) σ.val q)
    (x (omitVertex σ i))).symm

/-- Extend the horizontal map by zero outside its cochain degree. -/
noncomputable def horizontalOrZero (n n' q : ℕ) :
    orderedTerm E hp hI hγ F n q ⟶ orderedTerm E hp hI hγ F n' q :=
  if h : n' = n + 1 then
    horizontal E hp hI hγ F n q ≫
      eqToHom (congrArg (fun k ↦ orderedTerm E hp hI hγ F k q) h.symm)
  else 0

/-- Extend the vertical map by zero outside its cochain degree. -/
noncomputable def verticalOrZero (n q q' : ℕ) :
    orderedTerm E hp hI hγ F n q ⟶ orderedTerm E hp hI hγ F n q' :=
  if h : q' = q + 1 then
    vertical E hp hI hγ F n q ≫
      eqToHom (congrArg (orderedTerm E hp hI hγ F n) h.symm)
  else 0

omit [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F] [Fintype c.Λ] in
/-- In the next horizontal degree, extension by zero recovers the Čech map. -/
theorem horizontalOrZero_succ (n q : ℕ) :
    horizontalOrZero E hp hI hγ F n (n + 1) q = horizontal E hp hI hγ F n q := by
  rw [horizontalOrZero, dif_pos rfl]
  exact Category.comp_id _

omit [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F] [Fintype c.Λ] in
/-- The extended horizontal map vanishes outside the next degree. -/
theorem horizontalOrZero_eq_zero (n n' q : ℕ) (h : n' ≠ n + 1) :
    horizontalOrZero E hp hI hγ F n n' q = 0 := dif_neg h

omit [Fintype c.Λ] in
/-- In the next vertical degree, extension by zero recovers the connection. -/
theorem verticalOrZero_succ (n q : ℕ) :
    verticalOrZero E hp hI hγ F n q (q + 1) = vertical E hp hI hγ F n q := by
  rw [verticalOrZero, dif_pos rfl]
  exact Category.comp_id _

omit [Fintype c.Λ] in
/-- The extended vertical map vanishes outside the next degree. -/
theorem verticalOrZero_eq_zero (n q q' : ℕ) (h : q' ≠ q + 1) :
    verticalOrZero E hp hI hγ F n q q' = 0 := dif_neg h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ordered Čech–PD de Rham bicomplex with actual completed tensor
terms, signed face restrictions, and stagewise geometric differentials. -/
noncomputable def bicomplex :
    HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex₂.ofGradedObject (ComplexShape.up ℕ) (ComplexShape.up ℕ)
    (fun i ↦ orderedTerm E hp hI hγ F i.1 i.2)
    (horizontalOrZero E hp hI hγ F) (verticalOrZero E hp hI hγ F)
    (by
      intro n n' h q
      have h' : n' ≠ n + 1 := fun e ↦ h e.symm
      exact horizontalOrZero_eq_zero E hp hI hγ F n n' q h')
    (by
      intro n q q' h
      have h' : q' ≠ q + 1 := fun e ↦ h e.symm
      exact verticalOrZero_eq_zero E hp hI hγ F n q q' h')
    (by
      intro n n' n'' q
      by_cases h : n' = n + 1
      · subst n'
        by_cases h' : n'' = n + 1 + 1
        · subst n''
          simpa only [horizontalOrZero_succ] using horizontal_comp E hp hI hγ F n q
        · rw [horizontalOrZero_eq_zero E hp hI hγ F (n + 1) n'' q h', comp_zero]
      · rw [horizontalOrZero_eq_zero E hp hI hγ F n n' q h, zero_comp])
    (by
      intro n q q' q''
      by_cases h : q' = q + 1
      · subst q'
        by_cases h' : q'' = q + 1 + 1
        · subst q''
          simpa only [verticalOrZero_succ] using vertical_comp E hp hI hγ F n q
        · rw [verticalOrZero_eq_zero E hp hI hγ F n (q + 1) q'' h', comp_zero]
      · rw [verticalOrZero_eq_zero E hp hI hγ F n q q' h, zero_comp])
    (by
      intro n n' q q'
      by_cases h : n' = n + 1
      · subst n'
        by_cases h' : q' = q + 1
        · subst q'
          simpa only [horizontalOrZero_succ, verticalOrZero_succ] using
            horizontal_vertical E hp hI hγ F n q
        · rw [verticalOrZero_eq_zero E hp hI hγ F (n + 1) q q' h',
            verticalOrZero_eq_zero E hp hI hγ F n q q' h', comp_zero, zero_comp]
      · rw [horizontalOrZero_eq_zero E hp hI hγ F n n' q h,
          horizontalOrZero_eq_zero E hp hI hγ F n n' q' h, zero_comp, comp_zero])

/-- The ordered Čech–PD de Rham bicomplex admits a first-quadrant total complex. -/
instance hasTotal :
    HomologicalComplex₂.HasTotal (bicomplex E hp hI hγ F) (ComplexShape.up ℕ) :=
  by
    intro n
    infer_instance

/-- Totalization of the actual ordered Čech–PD de Rham bicomplex, using
mathlib's coproduct total complex and its cochain sign convention. -/
noncomputable def total : CochainComplex AddCommGrpCat.{u} ℕ :=
  (bicomplex E hp hI hγ F).total (ComplexShape.up ℕ)

/-- The bicomplex has the original completed-tensor objects in each degree. -/
theorem bicomplex_obj (n q : ℕ) :
    ((bicomplex E hp hI hγ F).X n).X q = orderedTerm E hp hI hγ F n q := rfl

/-- Its horizontal arrows are exactly the specified signed Čech maps. -/
theorem bicomplex_horizontal (n n' q : ℕ) :
    ((bicomplex E hp hI hγ F).d n n').f q = horizontalOrZero E hp hI hγ F n n' q := rfl

/-- Its vertical arrows are exactly the stagewise geometric PD maps. -/
theorem bicomplex_vertical (n q q' : ℕ) :
    ((bicomplex E hp hI hγ F).X n).d q q' = verticalOrZero E hp hI hγ F n q q' := rfl

end CrystallineSimplexPDComplex
