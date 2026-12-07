module

public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import ReasLib.RingTheory.MvPowerSeries.Noetherian
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Formal homotopies of complete local algebras

Finite-variable power-series cylinders carry a coefficient inclusion and a
constant-coefficient retraction. Formal homotopies are explicit cylinder triples;
postcomposition changes only their evaluation morphism.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

noncomputable section

/-- Split a series into a finite box of monomials and tails divisible by pure variable powers. -/
private theorem mvPowerSeries_mem_ideal_of_monomial {A σ : Type*} [CommRing A] [Finite σ]
    (J : Ideal (MvPowerSeries σ A)) (n : ℕ)
    (hX : ∀ i : σ, MvPowerSeries.X i ^ n ∈ J)
    (f : MvPowerSeries σ A)
    (hf : ∀ d : σ →₀ ℕ, d ≤ Finsupp.equivFunOnFinite.symm (fun _ ↦ n) →
      MvPowerSeries.monomial d (MvPowerSeries.coeff d f) ∈ J) : f ∈ J := by
  classical
  letI := Fintype.ofFinite σ
  let b : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ n)
  have hex : ∀ d : {d : σ →₀ ℕ // ¬d ≤ b}, ∃ i : σ, n ≤ d.val i := by
    rintro ⟨d, hd⟩
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬∀ i, d i ≤ b i from hd)
    exact ⟨i, Nat.le_of_lt (by simpa [b] using lt_of_not_ge hi)⟩
  choose index hindex using hex
  let tail (i : σ) : MvPowerSeries σ A := fun d ↦
    if hd : d ≤ b then 0 else if index ⟨d, hd⟩ = i then MvPowerSeries.coeff d f else 0
  have htail (i : σ) : tail i ∈ J := by
    have hdiv : MvPowerSeries.X i ^ n ∣ tail i := by
      rw [MvPowerSeries.X_pow_dvd_iff]
      intro d hd
      change (if h : d ≤ b then 0 else
        if index ⟨d, h⟩ = i then MvPowerSeries.coeff d f else 0) = 0
      split_ifs with h h'
      · rfl
      · exact (Nat.not_le_of_lt hd (h' ▸ hindex ⟨d, h⟩)).elim
      · rfl
    obtain ⟨g, hg⟩ := hdiv
    rw [hg]
    exact J.mul_mem_right g (hX i)
  have hlow : (∑ d ∈ Finset.Iic b,
      MvPowerSeries.monomial d (MvPowerSeries.coeff d f)) ∈ J := by
    apply J.sum_mem
    intro d hd
    exact hf d (Finset.mem_Iic.mp hd)
  have hdecomp : f = (∑ d ∈ Finset.Iic b,
      MvPowerSeries.monomial d (MvPowerSeries.coeff d f)) + ∑ i, tail i := by
    ext d
    simp only [map_add, map_sum, MvPowerSeries.coeff_monomial]
    by_cases hd : d ≤ b
    · simp [tail, MvPowerSeries.coeff_apply, hd]
    · simp [tail, MvPowerSeries.coeff_apply, hd, eq_comm]
  rw [hdecomp]
  exact J.add_mem hlow (J.sum_mem fun i _ ↦ htail i)

/-- Finite-variable power series over a Noetherian complete local algebra are
complete for their maximal-adic topology. -/
instance instIsCompleteLocalRingMvPowerSeries (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    IsCompleteLocalRing (MvPowerSeries (Fin r) R.carrier) := by
  classical
  letI := R.isLocalRing
  letI := R.isNoetherianRing
  letI := R.isCompleteLocalRing
  letI : WithIdeal R.carrier := ⟨IsLocalRing.maximalIdeal R.carrier⟩
  letI : CompleteSpace R.carrier :=
    (IsAdic.isAdicComplete_iff (show IsAdic (IsLocalRing.maximalIdeal R.carrier) from rfl)).mp
      inferInstance |>.1
  letI : T2Space R.carrier :=
    (IsAdic.isAdicComplete_iff (show IsAdic (IsLocalRing.maximalIdeal R.carrier) from rfl)).mp
      inferInstance |>.2
  open scoped MvPowerSeries.WithPiTopology in
    have hcomplete : IsAdicComplete
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) R.carrier))
        (MvPowerSeries (Fin r) R.carrier) := by
      let m := IsLocalRing.maximalIdeal R.carrier
      let M := IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) R.carrier)
      have hmem (f : MvPowerSeries (Fin r) R.carrier) :
          f ∈ M ↔ MvPowerSeries.constantCoeff f ∈ m := by
        simp only [M, m, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          MvPowerSeries.isUnit_iff_constantCoeff]
      have hC : m.map (MvPowerSeries.C (σ := Fin r)) ≤ M := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        exact (hmem _).mpr (by simpa using ha)
      have hX (i : Fin r) : (MvPowerSeries.X i : MvPowerSeries (Fin r) R.carrier) ∈ M :=
        (hmem _).mpr (by simpa using m.zero_mem)
      -- Only finite generation of the coefficient maximal ideal is needed here.
      have hfg : M.FG := by
        let V : Ideal (MvPowerSeries (Fin r) R.carrier) :=
          Ideal.span (Set.range MvPowerSeries.X)
        have hgen : M = m.map MvPowerSeries.C ⊔ V := by
          apply le_antisymm
          · intro f hf
            apply mvPowerSeries_mem_ideal_of_monomial (m.map MvPowerSeries.C ⊔ V) 1
            · intro i
              simpa only [pow_one] using
                (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)) :
                  MvPowerSeries.X i ∈ m.map MvPowerSeries.C ⊔ V)
            · intro d hd
              by_cases hzero : d = 0
              · subst d
                exact Submodule.mem_sup_left
                  (Ideal.mem_map_of_mem MvPowerSeries.C ((hmem f).mp hf))
              · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
                  by_contra! h
                  exact hzero (Finsupp.ext h)
                have hdiv : MvPowerSeries.X i ∣
                    MvPowerSeries.monomial d (MvPowerSeries.coeff d f) := by
                  apply (MvPowerSeries.X_dvd_iff (s := i)).mpr
                  intro e he
                  exact MvPowerSeries.coeff_monomial_ne
                    (fun (h : e = d) ↦ hi (by simpa only [← h] using he)) _
                exact (m.map MvPowerSeries.C ⊔ V).mem_of_dvd hdiv
                  (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
          · refine sup_le hC (Ideal.span_le.mpr ?_)
            rintro _ ⟨i, rfl⟩
            exact hX i
        rw [hgen]
        exact Submodule.FG.sup (Ideal.FG.map m.fg_of_isNoetherianRing MvPowerSeries.C)
          (Submodule.fg_span (Set.finite_range MvPowerSeries.X))
      -- A finite set of coefficient conditions gives a neighborhood inside each power.
      have hopen : ∀ n : ℕ,
          IsOpen (↑(M ^ n) : Set (MvPowerSeries (Fin r) R.carrier)) := by
        intro n
        let b : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ n)
        let S : Set (MvPowerSeries (Fin r) R.carrier) :=
          ⋂ d ∈ Finset.Iic b, (MvPowerSeries.coeff d) ⁻¹' (↑(m ^ n) : Set R.carrier)
        have hopenS : IsOpen S := by
          apply isOpen_biInter_finset
          intro d hd
          exact ((isAdic_iff.mp (show IsAdic m from rfl)).1 n).preimage
            (MvPowerSeries.WithPiTopology.continuous_coeff R.carrier d)
        have hzero : (0 : MvPowerSeries (Fin r) R.carrier) ∈ S := by
          simp only [S, Set.mem_iInter, Set.mem_preimage, map_zero]
          exact fun _ _ ↦ (m ^ n).zero_mem
        apply (M ^ n).toAddSubgroup.isOpen_of_mem_nhds
        apply Filter.mem_of_superset (hopenS.mem_nhds hzero)
        intro f hf
        apply mvPowerSeries_mem_ideal_of_monomial (M ^ n) n
        · intro i
          exact Ideal.pow_mem_pow (hX i) n
        · intro d hd
          have ha := Set.mem_iInter.mp (Set.mem_iInter.mp hf d) (Finset.mem_Iic.mpr hd)
          have hc : MvPowerSeries.C (MvPowerSeries.coeff d f) ∈ M ^ n :=
            (Ideal.pow_right_mono hC n)
              (by simpa only [Ideal.map_pow] using Ideal.mem_map_of_mem MvPowerSeries.C ha)
          simpa only [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
            zero_add, mul_one] using (M ^ n).mul_mem_right (MvPowerSeries.monomial d 1) hc
      -- Topological nilpotence and finite generation make these powers cofinal.
      have hAdic : IsAdic M := by
        rw [isAdic_iff]
        refine ⟨hopen, fun U hU ↦ ?_⟩
        obtain ⟨J, hJ, hJU⟩ :=
          (IsLinearTopology.hasBasis_open_ideal
            (R := MvPowerSeries (Fin r) R.carrier)).mem_iff.mp hU
        have hrad : M ≤ J.radical := by
          intro f hf
          have hnil : IsTopologicallyNilpotent f :=
            MvPowerSeries.LinearTopology.isTopologicallyNilpotent_of_constantCoeff
              (WithIdeal.isTopologicallyNilpotent_of_mem ((hmem f).mp hf))
          exact hnil.exists_pow_mem_of_mem_nhds (hJ.mem_nhds J.zero_mem)
        obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hfg
        exact ⟨n, fun f hf ↦ hJU (hn hf)⟩
      exact hAdic.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  exact { toIsAdicComplete := hcomplete }

/-- The coefficient inclusion of a finite-variable power-series algebra. -/
def mvPowerSeriesCAlgHom (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    @AlgHom Λ R.carrier (MvPowerSeries (Fin r) R.carrier) _ _ _
      R.algebra (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra) :=
  @AlgHom.mk Λ R.carrier (MvPowerSeries (Fin r) R.carrier) _ _ _
    R.algebra (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra)
    MvPowerSeries.C (by
      letI := R.algebra
      intro a
      exact MvPowerSeries.algebraMap_apply.symm)

/-- The coefficient inclusion is a local homomorphism. -/
instance instIsLocalHom_mvPowerSeriesCAlgHom (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    IsLocalHom (mvPowerSeriesCAlgHom R r) := by
  constructor
  intro a ha
  exact (MvPowerSeries.constantCoeff (σ := Fin r)).isUnit_map ha

/-- The constant-coefficient projection of a finite-variable power-series algebra. -/
def mvPowerSeriesConstantCoeffAlgHom (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    @AlgHom Λ (MvPowerSeries (Fin r) R.carrier) R.carrier _ _ _
      (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra) R.algebra :=
  @AlgHom.mk Λ (MvPowerSeries (Fin r) R.carrier) R.carrier _ _ _
    (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra) R.algebra
    MvPowerSeries.constantCoeff (by
      letI := R.algebra
      intro a
      rw [MvPowerSeries.algebraMap_apply]
      rfl)

/-- The constant-coefficient projection is a local homomorphism. -/
instance instIsLocalHom_mvPowerSeriesConstantCoeffAlgHom
    (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    IsLocalHom (mvPowerSeriesConstantCoeffAlgHom R r) := by
  constructor
  intro a ha
  exact MvPowerSeries.isUnit_iff_constantCoeff.mpr ha

/-- Constant coefficients identify the residue field of a finite-variable
power-series algebra with the chosen residue field of its coefficient algebra. -/
def mvPowerSeriesResidueFieldIso (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    @AlgEquiv Λ
      (@ResidueField (MvPowerSeries (Fin r) R.carrier) _
        (@MvPowerSeries.instIsLocalRing (Fin r) R.carrier _ R.isLocalRing)) k _ _ _
      (@ResidueField.algebra (MvPowerSeries (Fin r) R.carrier) _
        (@MvPowerSeries.instIsLocalRing (Fin r) R.carrier _ R.isLocalRing) Λ _
        (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra)) _ :=
  let seriesAlgebra := @MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra
  let seriesLocalRing := @MvPowerSeries.instIsLocalRing (Fin r) R.carrier _ R.isLocalRing
  let seriesResidueAlgebra :=
    @ResidueField.algebra (MvPowerSeries (Fin r) R.carrier) _ seriesLocalRing Λ _ seriesAlgebra
  let coefficientResidueAlgebra :=
    @ResidueField.algebra R.carrier _ R.isLocalRing Λ _ R.algebra
  @AlgEquiv.trans Λ _ _ k _ _ _ _ seriesResidueAlgebra coefficientResidueAlgebra _
    (@AlgEquiv.ofAlgHom Λ _ _ _ _ _ seriesResidueAlgebra coefficientResidueAlgebra
      (@ResidueField.mapAlgHom Λ (MvPowerSeries (Fin r) R.carrier) R.carrier
        _ _ seriesLocalRing _ R.isLocalRing seriesAlgebra R.algebra
        (mvPowerSeriesConstantCoeffAlgHom R r)
        (instIsLocalHom_mvPowerSeriesConstantCoeffAlgHom R r))
      (@ResidueField.mapAlgHom Λ R.carrier (MvPowerSeries (Fin r) R.carrier)
        _ _ R.isLocalRing _ seriesLocalRing R.algebra seriesAlgebra
        (mvPowerSeriesCAlgHom R r) (instIsLocalHom_mvPowerSeriesCAlgHom R r))
      (by
        letI := R.isLocalRing
        letI := R.algebra
        apply AlgHom.ext
        intro x
        obtain ⟨a, rfl⟩ := @residue_surjective R.carrier _ R.isLocalRing x
        change residue R.carrier (MvPowerSeries.constantCoeff (MvPowerSeries.C a)) =
          residue R.carrier a
        rw [MvPowerSeries.constantCoeff_C])
      (by
        letI := R.isLocalRing
        letI := R.algebra
        apply AlgHom.ext
        intro x
        letI : IsLocalHom (mvPowerSeriesConstantCoeffAlgHom R r).toRingHom :=
          ⟨fun a ha => MvPowerSeries.isUnit_iff_constantCoeff.mpr ha⟩
        apply (ResidueField.map (mvPowerSeriesConstantCoeffAlgHom R r).toRingHom).injective
        obtain ⟨a, rfl⟩ := @residue_surjective (MvPowerSeries (Fin r) R.carrier) _
          seriesLocalRing x
        change residue R.carrier (MvPowerSeries.constantCoeff
            (MvPowerSeries.C (MvPowerSeries.constantCoeff a))) =
          residue R.carrier (MvPowerSeries.constantCoeff a)
        rw [MvPowerSeries.constantCoeff_C])) R.residueFieldIso

/-- The finite-variable power-series cylinder of a complete local algebra,
with its induced algebra structure and residue identification. -/
def mvPowerSeries (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    CompleteLocalAlgCat Λ k :=
  @of Λ k _ _ _ _ _ (MvPowerSeries (Fin r) R.carrier) _
    (@MvPowerSeries.instAlgebra (Fin r) Λ R.carrier _ _ R.algebra)
    (@MvPowerSeries.instIsNoetherianRing R.carrier _ (Fin r) _ R.isNoetherianRing)
    (instIsCompleteLocalRingMvPowerSeries R r) (mvPowerSeriesResidueFieldIso R r)

/-- The carrier of a power-series cylinder is the finite-variable power-series ring. -/
theorem mvPowerSeries_carrier (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    (R.mvPowerSeries r).carrier = MvPowerSeries (Fin r) R.carrier := rfl

/-- The coefficient inclusion as a residue-compatible morphism of complete local algebras. -/
def mvPowerSeriesC (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    R ⟶ R.mvPowerSeries r :=
  Hom.of (mvPowerSeriesCAlgHom R r) (instIsLocalHom_mvPowerSeriesCAlgHom R r) (by
    letI := R.isLocalRing
    letI := R.algebra
    apply AlgHom.ext
    intro x
    obtain ⟨a, rfl⟩ := residue_surjective x
    change R.residueFieldIso (residue R.carrier
        (MvPowerSeries.constantCoeff (MvPowerSeries.C a))) =
      R.residueFieldIso (residue R.carrier a)
    rw [MvPowerSeries.constantCoeff_C])

/-- The constant-coefficient projection as a residue-compatible morphism of
complete local algebras. -/
def mvPowerSeriesConstantCoeff (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    R.mvPowerSeries r ⟶ R :=
  Hom.of (mvPowerSeriesConstantCoeffAlgHom R r)
    (instIsLocalHom_mvPowerSeriesConstantCoeffAlgHom R r) (by
      letI := R.isLocalRing
      letI := R.algebra
      letI := (R.mvPowerSeries r).isLocalRing
      letI := (R.mvPowerSeries r).algebra
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := residue_surjective x
      rfl)

/-- The underlying algebra map of the cylinder inclusion is the coefficient inclusion. -/
theorem mvPowerSeriesC_hom (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    (R.mvPowerSeriesC r).hom = mvPowerSeriesCAlgHom R r := rfl

/-- The underlying algebra map of the cylinder projection is the constant-coefficient map. -/
theorem mvPowerSeriesConstantCoeff_hom (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    (R.mvPowerSeriesConstantCoeff r).hom = mvPowerSeriesConstantCoeffAlgHom R r := rfl

/-- The constant-coefficient projection retracts the coefficient inclusion. -/
theorem mvPowerSeriesC_comp_constantCoeff (R : CompleteLocalAlgCat Λ k) (r : ℕ) :
    R.mvPowerSeriesC r ≫ R.mvPowerSeriesConstantCoeff r = 𝟙 R := by
  have ext {f g : R ⟶ R} (h : f.hom = g.hom) : f = g := by
    rcases f with ⟨f, hf, hrf⟩
    rcases g with ⟨g, hg, hrg⟩
    cases h
    rfl
  apply ext
  letI := R.algebra
  apply AlgHom.ext
  intro a
  rfl

/-- A formal homotopy is a finite-variable cylinder triple relating two
morphisms of complete local algebras. -/
structure FormalHomotopy {R S : CompleteLocalAlgCat Λ k} (f g : R ⟶ S) where
  /-- The number of power-series variables. -/
  r : ℕ
  /-- The cylinder map out of the coefficient algebra. -/
  h : R ⟶ R.mvPowerSeries r
  /-- The evaluation map from the cylinder to the target algebra. -/
  k : R.mvPowerSeries r ⟶ S
  /-- The cylinder map reduces to the identity under constant coefficients. -/
  h_comp_constantCoeff : h ≫ R.mvPowerSeriesConstantCoeff r = 𝟙 R
  /-- Evaluating the coefficient inclusion recovers the first morphism. -/
  C_comp_k : R.mvPowerSeriesC r ≫ k = f
  /-- Evaluating the cylinder map recovers the second morphism. -/
  h_comp_k : h ≫ k = g

/-- A formal homotopy satisfies the constant-coefficient retraction and both
evaluation identities. -/
theorem FormalHomotopy.spec {R S : CompleteLocalAlgCat Λ k} {f g : R ⟶ S}
    (H : FormalHomotopy f g) :
    H.h ≫ R.mvPowerSeriesConstantCoeff H.r = 𝟙 R ∧
      R.mvPowerSeriesC H.r ≫ H.k = f ∧ H.h ≫ H.k = g :=
  ⟨H.h_comp_constantCoeff, H.C_comp_k, H.h_comp_k⟩

/-- Postcomposing the evaluation map of a formal homotopy preserves its
number of variables and cylinder map. -/
def FormalHomotopy.compRight {R S T : CompleteLocalAlgCat Λ k} {f₁ f₂ : R ⟶ S}
    (H : FormalHomotopy f₁ f₂) (g : S ⟶ T) :
    FormalHomotopy (f₁ ≫ g) (f₂ ≫ g) where
  r := H.r
  h := H.h
  k := H.k ≫ g
  h_comp_constantCoeff := H.h_comp_constantCoeff
  C_comp_k := congrArg (fun f => f ≫ g) H.C_comp_k
  h_comp_k := congrArg (fun f => f ≫ g) H.h_comp_k

/-- Morphisms of complete local algebras are formally homotopic when an
explicit formal homotopy exists. -/
def FormallyHomotopic {R S : CompleteLocalAlgCat Λ k} (f g : R ⟶ S) : Prop :=
  Nonempty (FormalHomotopy f g)

/-- Formal homotopy is equivalent to the existence of a finite-variable
cylinder triple satisfying the retraction and evaluation identities. -/
theorem FormallyHomotopic.iff {R S : CompleteLocalAlgCat Λ k} (f g : R ⟶ S) :
    FormallyHomotopic f g ↔
      ∃ (r : ℕ) (h : R ⟶ R.mvPowerSeries r) (k : R.mvPowerSeries r ⟶ S),
        h ≫ R.mvPowerSeriesConstantCoeff r = 𝟙 R ∧
          R.mvPowerSeriesC r ≫ k = f ∧ h ≫ k = g := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.r, H.h, H.k, H.spec⟩
  · rintro ⟨r, h, k, hc, hk, hk'⟩
    exact ⟨⟨r, h, k, hc, hk, hk'⟩⟩

/-- Postcomposition by a morphism of complete local algebras preserves
formal homotopy. -/
theorem FormallyHomotopic.compRight {R S S' : CompleteLocalAlgCat Λ k}
    {f₁ f₂ : R ⟶ S} (h : FormallyHomotopic f₁ f₂) (g : S ⟶ S') :
    FormallyHomotopic (f₁ ≫ g) (f₂ ≫ g) := by
  rcases h with ⟨H⟩
  exact ⟨H.compRight g⟩

end

end CompleteLocalAlgCat
