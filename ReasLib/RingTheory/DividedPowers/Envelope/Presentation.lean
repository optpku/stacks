module

public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.DividedPowers.Envelope.Universal
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal

@[expose] public section

open DividedPowers

universe u v

namespace DPPolynomial

/-- Ring homomorphisms from indexed divided-power polynomials agree if they agree on
coefficients and on every divided power of an individual variable. -/
theorem ringHom_ext_dp {A : Type u} [CommSemiring A] {ι : Type v}
    {C : Type w} [CommSemiring C] (φ ψ : DPPolynomial A ι →+* C)
    (hbase : φ.comp (algebraMap A (DPPolynomial A ι)) =
      ψ.comp (algebraMap A (DPPolynomial A ι)))
    (hdp : ∀ (n : ℕ) (i : ι), φ (dp A n i) = ψ (dp A n i)) : φ = ψ := by
  classical
  letI : Algebra A C := (φ.comp (algebraMap A (DPPolynomial A ι))).toAlgebra
  let φₐ : DPPolynomial A ι →ₐ[A] C := { φ with commutes' := fun _ ↦ rfl }
  let ψₐ : DPPolynomial A ι →ₐ[A] C :=
    { ψ with commutes' := fun a ↦ (RingHom.congr_fun hbase a).symm }
  have h : φₐ = ψₐ := by
    apply DividedPowerAlgebra.algHom_ext
    intro n m
    have hm : m.support.sum (fun i ↦ m i • Finsupp.single i 1) = m := by
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using m.sum_single
    rw [← hm, DividedPowerAlgebra.dp_sum_smul]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simp only [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact hdp _ _
  exact congrArg AlgHom.toRingHom h

end DPPolynomial

namespace DividedPowerEnvelope

/-- The variable and positive divided-power coefficient relations for the presentation of an
envelope. -/
def presentationRelations
    {B : Type u} [CommRing B] {I : Ideal B} (γ : DividedPowers I)
    {T : Type v} (f : T → B) : Set (DPPolynomial B T) :=
  Set.range (fun t : T ↦
    DPPolynomial.X B t - algebraMap B (DPPolynomial B T) (f t)) ∪
    {x | ∃ (n : ℕ) (r : T →₀ B) (r₀ : B),
      n ≠ 0 ∧ r₀ ∈ I ∧ r.sum (fun t a ↦ a * f t) = r₀ ∧
        x = dpow (DPPolynomial.dividedPowers γ) n
          (r.sum (fun t a ↦ algebraMap B (DPPolynomial B T) a * DPPolynomial.X B t) -
            algebraMap B (DPPolynomial B T) r₀)}

/-- Every variable relation belongs to `presentationRelations`. -/
theorem presentationRelations_variable_mem
    {B : Type u} [CommRing B] {I : Ideal B} (γ : DividedPowers I)
    {T : Type v} (f : T → B) (t : T) :
    DPPolynomial.X B t - algebraMap B (DPPolynomial B T) (f t) ∈
      presentationRelations γ f := by
  exact Or.inl ⟨t, rfl⟩

/-- Every positive divided-power coefficient relation belongs to `presentationRelations`. -/
theorem presentationRelations_dpow_mem
    {B : Type u} [CommRing B] {I : Ideal B} (γ : DividedPowers I)
    {T : Type v} (f : T → B) (n : ℕ) (r : T →₀ B) (r₀ : B)
    (hn : n ≠ 0) (hr₀ : r₀ ∈ I) (hrel : r.sum (fun t a ↦ a * f t) = r₀) :
    dpow (DPPolynomial.dividedPowers γ) n
        (r.sum (fun t a ↦ algebraMap B (DPPolynomial B T) a * DPPolynomial.X B t) -
          algebraMap B (DPPolynomial B T) r₀) ∈ presentationRelations γ f := by
  exact Or.inr ⟨n, r, r₀, hn, hr₀, hrel, rfl⟩

/-- The canonical divided-power morphism from the polynomial presentation to an envelope. -/
noncomputable def presentationMap
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J) :
    DividedPowers.DPMorphism
      (DPPolynomial.dividedPowers γ : DividedPowers (DPPolynomial.ideal B T I))
      E.D.dividedPowers :=
  DPPolynomial.dpLift E.base
    (fun t ↦ ⟨E.toD (f t), E.ideal_map (Ideal.mem_map_of_mem E.toD (hf t))⟩)

/-- The presentation morphism sends each formal variable to the corresponding envelope element. -/
@[simp]
theorem presentationMap_apply_X
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J) (t : T) :
    presentationMap γ hIJ E f hf (DPPolynomial.X B t) = E.toD (f t) := by
  exact DPPolynomial.dpLift_X _ _ t

/-- The presentation morphism restricts to the envelope base map on coefficients. -/
theorem presentationMap_comp_algebraMap
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J) :
    (presentationMap γ hIJ E f hf).toRingHom.comp
        (algebraMap B (DPPolynomial B T)) = E.base.toRingHom := by
  exact DPPolynomial.lift_comp_algebraMap _ _

/-- The specified presentation relations vanish in every compatible envelope diagram.
This direction needs neither generators for `J/I` nor universality. -/
theorem presentationRelations_le_ker
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J) :
    Ideal.span (presentationRelations γ f) ≤
      RingHom.ker (presentationMap γ hIJ E f hf).toRingHom := by
  classical
  let g := (presentationMap γ hIJ E f hf).toRingHom
  have hc (b : B) : g (algebraMap B (DPPolynomial B T) b) = E.toD b := by
    exact (RingHom.congr_fun (presentationMap_comp_algebraMap γ hIJ E f hf) b).trans
      (RingHom.congr_fun E.base_toD b)
  have hX (t : T) : g (DPPolynomial.X B t) = E.toD (f t) :=
    presentationMap_apply_X γ hIJ E f hf t
  rw [Ideal.span_le]
  rintro x (⟨t, rfl⟩ | ⟨n, r, r₀, hn, hr₀, hrel, rfl⟩)
  · change g (_ - _) = 0
    rw [map_sub, hc, hX, sub_self]
  · let z := r.sum (fun t a ↦ algebraMap B (DPPolynomial B T) a * DPPolynomial.X B t) -
        algebraMap B (DPPolynomial B T) r₀
    have hz : z ∈ DPPolynomial.ideal B T I := by
      apply Submodule.sub_mem
      · exact Submodule.sum_mem _ fun t _ ↦
          Ideal.mul_mem_left _ _ (DPPolynomial.X_mem_ideal B T I t)
      · exact DPPolynomial.algebraMap_mem_ideal B T I hr₀
    have heval : g z = 0 := by
      dsimp only [z]
      rw [map_sub, map_finsuppSum, hc]
      simp_rw [map_mul, hc, hX, ← map_mul]
      rw [← map_finsuppSum, hrel, sub_self]
    change g ((DPPolynomial.dividedPowers γ).dpow n z) = 0
    rw [(presentationMap γ hIJ E f hf).isDPMorphism.map_dpow hz, heval,
      E.D.dividedPowers.dpow_eval_zero hn]

set_option backward.isDefEq.respectTransparency false in
/-- For generators of an ideal over the base divided-power ideal, the canonical polynomial
presentation map to a universal envelope is surjective and sends each variable to its generator. -/
theorem presentationMap_surjective
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (RingHom.id B) hIJ E)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J)
    (hgen : J = I + Ideal.span (Set.range f)) :
    Function.Surjective (presentationMap γ hIJ E f hf).toRingHom ∧
      ∀ t : T, presentationMap γ hIJ E f hf (DPPolynomial.X B t) = E.toD (f t) := by
  classical
  let g := presentationMap γ hIJ E f hf
  let P := DPPolynomial.ideal B T I
  let δ := DPPolynomial.dividedPowers (ι := T) γ
  let S := g.toRingHom.range
  let q := g.toRingHom.rangeRestrict
  let L := P.map q
  have hker : RingHom.ker q = RingHom.ker g.toRingHom := by
    ext x
    change (q x = 0) ↔ (g x = 0)
    exact Subtype.ext_iff
  have hsub : IsSubDPIdeal δ (RingHom.ker q ⊓ P) := by
    rw [hker]
    exact isSubDPIdeal_ker δ E.D.dividedPowers g.isDPMorphism
  let ε : DividedPowers L := Quotient.OfSurjective.dividedPowers δ
    g.toRingHom.rangeRestrict_surjective rfl hsub
  let D := DividedPowerRing.of S L ε
  let qDP : DPMorphism δ ε := DPMorphism.mk'
    (Quotient.OfSurjective.isDPMorphism δ g.toRingHom.rangeRestrict_surjective rfl hsub)
  let φ : B →+* D := q.comp (algebraMap B (DPPolynomial B T))
  have hφbase : IsDPMorphism γ ε (φ.comp (RingHom.id B)) := by
    rw [RingHom.comp_id]
    exact (Quotient.OfSurjective.isDPMorphism δ
      g.toRingHom.rangeRestrict_surjective rfl hsub).comp ε
        (DPPolynomial.dividedPowers_algebraMap_isDPMorphism (ι := T) γ)
  have hcoeff : g.toRingHom.comp (algebraMap B (DPPolynomial B T)) = E.toD := by
    exact (presentationMap_comp_algebraMap γ hIJ E f hf).trans
      (E.base_toD.trans (RingHom.comp_id _))
  have hφJ : Ideal.map φ J ≤ L := by
    rw [Ideal.map_le_iff_le_comap, hgen, Ideal.add_eq_sup, sup_le_iff]
    constructor
    · intro b hb
      exact Ideal.mem_map_of_mem q (DPPolynomial.algebraMap_mem_ideal B T I hb)
    · rw [Ideal.span_le]
      rintro b ⟨t, rfl⟩
      have ht : φ (f t) = q (DPPolynomial.X B t) := by
        apply Subtype.ext
        exact (RingHom.congr_fun hcoeff (f t)).trans
          (presentationMap_apply_X γ hIJ E f hf t).symm
      change φ (f t) ∈ L
      rw [ht]
      exact Ideal.mem_map_of_mem q (DPPolynomial.X_mem_ideal B T I t)
  let j : D →+* E.D := S.subtype
  have hj : IsDPMorphism ε E.D.dividedPowers j := by
    constructor
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨p, hp, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective q g.toRingHom.rangeRestrict_surjective).mp hx
      exact g.ideal_comp (Ideal.mem_map_of_mem g.toRingHom hp)
    · intro n x hx
      obtain ⟨p, hp, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective q g.toRingHom.rangeRestrict_surjective).mp hx
      change E.D.dividedPowers.dpow n (g p) = j (ε.dpow n (q p))
      rw [Quotient.OfSurjective.dpow_apply δ
        g.toRingHom.rangeRestrict_surjective rfl hsub hp]
      exact g.dpow_comp p hp
  obtain ⟨ψ, hψ, _⟩ := hE φ hφbase hφJ
  have hEbase : IsDPMorphism γ E.D.dividedPowers (E.toD.comp (RingHom.id B)) := by
    rw [← E.base_toD]
    exact E.base.isDPMorphism
  have hcomp : (DPMorphism.mk' hj).comp ψ = DPMorphism.id E.D.dividedPowers := by
    apply (hE E.toD hEbase E.ideal_map).unique
    · change j.comp (ψ.toRingHom.comp E.toD) = E.toD
      rw [hψ]
      exact hcoeff
    · rfl
  refine ⟨?_, presentationMap_apply_X γ hIJ E f hf⟩
  intro d
  obtain ⟨p, hp⟩ := g.toRingHom.rangeRestrict_surjective (ψ d)
  refine ⟨p, ?_⟩
  exact (congrArg j hp).trans (DFunLike.congr_fun hcomp d)

/-- The same-universe universal property supplies factorizations into larger rings as well.
Factor the polynomial evaluation through its kernel quotient, which is a small divided-power
ring, and then apply the given universal property to that quotient. -/
theorem IsUniversal.exists_lift
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : IsUniversal γ (RingHom.id B) hIJ E)
    {C : Type w} [CommRing C] {L : Ideal C} (δ : DividedPowers L)
    (φ : B →+* C) (hbase : IsDPMorphism γ δ φ) (hφ : Ideal.map φ J ≤ L) :
    ∃ ψ : E.D →+* C, IsDPMorphism E.D.dividedPowers δ ψ ∧ ψ.comp E.toD = φ := by
  classical
  let P := DPPolynomial.ideal B J I
  let ε := DPPolynomial.dividedPowers (ι := J) γ
  let x : J → L := fun j ↦ ⟨φ j, hφ (Ideal.mem_map_of_mem φ j.property)⟩
  let g := DPPolynomial.lift (DPMorphism.mk' hbase) x
  have hg : IsDPMorphism ε δ g :=
    DPPolynomial.lift_isDPMorphism (DPPolynomial.dividedPowers_isCanonical _) _ _
  have hc (b : B) : g (algebraMap B (DPPolynomial B J) b) = φ b :=
    RingHom.congr_fun (DPPolynomial.lift_comp_algebraMap (DPMorphism.mk' hbase) x) b
  let q := Ideal.Quotient.mk (RingHom.ker g)
  let ε' := Quotient.dividedPowers ε (isSubDPIdeal_ker ε δ hg)
  let D := DividedPowerRing.of (DPPolynomial B J ⧸ RingHom.ker g) (P.map q) ε'
  have hq : IsDPMorphism ε ε' q := Quotient.isDPMorphism ε (isSubDPIdeal_ker ε δ hg)
  let φ' := q.comp (algebraMap B (DPPolynomial B J))
  have hbase' : IsDPMorphism γ ε' (φ'.comp (RingHom.id B)) := by
    rw [RingHom.comp_id]
    exact hq.comp ε' (DPPolynomial.dividedPowers_algebraMap_isDPMorphism (ι := J) γ)
  have hJ' : Ideal.map φ' J ≤ D.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro j hj
    have hX : φ' j = q (DPPolynomial.X B (⟨j, hj⟩ : J)) := by
      apply sub_eq_zero.mp
      change q (algebraMap B (DPPolynomial B J) j) - q (DPPolynomial.X B ⟨j, hj⟩) = 0
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      change g (_ - _) = 0
      rw [map_sub, hc, DPPolynomial.lift_X]
      exact sub_self _
    change φ' j ∈ P.map q
    rw [hX]
    exact Ideal.mem_map_of_mem q (DPPolynomial.X_mem_ideal B J I _)
  obtain ⟨η, hη, _⟩ := hE (T := D) φ' hbase' hJ'
  let ψ₀ : D →+* C := Ideal.Quotient.lift _ g (fun _ h ↦ h)
  have hψ₀ : IsDPMorphism ε' δ ψ₀ := by
    apply IsDPMorphism.of_comp ε ε' δ q ψ₀ rfl hq
    exact hg
  refine ⟨ψ₀.comp η.toRingHom, hψ₀.comp δ η.isDPMorphism, ?_⟩
  rw [RingHom.comp_assoc, hη]
  change ψ₀.comp (q.comp (algebraMap B (DPPolynomial B J))) = φ
  apply RingHom.ext
  intro b
  change g (algebraMap B (DPPolynomial B J) b) = φ b
  exact hc b

/-- The relation ideal of the explicit presentation has a divided-power-stable
intersection with the polynomial divided-power ideal (Stacks 07HC). The auxiliary ideal
is generated by the coefficient divided-power relations and by positive variable divided
powers times variable relations. -/
theorem presentationRelations_isSubDPIdeal
    {B : Type u} [CommRing B] {I : Ideal B} (γ : DividedPowers I)
    {T : Type v} (f : T → B) :
    IsSubDPIdeal (DPPolynomial.dividedPowers γ)
      (Ideal.span (presentationRelations γ f) ⊓ DPPolynomial.ideal B T I) := by
  classical
  let P := DPPolynomial.ideal B T I
  let δ := DPPolynomial.dividedPowers (ι := T) γ
  let V := fun t ↦ DPPolynomial.X B t - algebraMap B (DPPolynomial B T) (f t)
  let Z := fun (r : T →₀ B) (r₀ : B) ↦
    r.sum (fun t a ↦ algebraMap B (DPPolynomial B T) a * DPPolynomial.X B t) -
      algebraMap B (DPPolynomial B T) r₀
  let S : Set (DPPolynomial B T) := {x | ∃ (n : ℕ) (r : T →₀ B) (r₀ : B),
    n ≠ 0 ∧ r₀ ∈ I ∧ r.sum (fun t a ↦ a * f t) = r₀ ∧ x = δ.dpow n (Z r r₀)}
  let W := fun q : T × ℕ+ × T ↦ DPPolynomial.dp B q.2.1 q.1 * V q.2.2
  let L := Ideal.span (S ∪ Set.range W)
  let K := Ideal.span (presentationRelations γ f)
  have hZ (r : T →₀ B) (r₀ : B) (h₀ : r₀ ∈ I) : Z r r₀ ∈ P := by
    apply Submodule.sub_mem
    · exact Submodule.sum_mem _ fun t _ ↦
        Ideal.mul_mem_left _ _ (DPPolynomial.X_mem_ideal B T I t)
    · exact DPPolynomial.algebraMap_mem_ideal B T I h₀
  have hS (x : DPPolynomial B T) (hx : x ∈ S) : x ∈ K ∧ x ∈ P := by
    obtain ⟨n, r, r₀, hn, h₀, hr, rfl⟩ := hx
    exact ⟨Ideal.subset_span (Or.inr ⟨n, r, r₀, hn, h₀, hr, rfl⟩),
      δ.dpow_mem hn (hZ r r₀ h₀)⟩
  have hW (q : T × ℕ+ × T) : W q ∈ K ∧ W q ∈ P := by
    exact ⟨K.mul_mem_left _ (Ideal.subset_span (Or.inl ⟨q.2.2, rfl⟩)),
      P.mul_mem_right _ (DPPolynomial.dp_mem_ideal B T I q.2.1 q.1)⟩
  have hLK : L ≤ K := Ideal.span_le.mpr (by
    rintro x (hx | ⟨q, rfl⟩)
    · exact (hS x hx).1
    · exact (hW q).1)
  have hLP : L ≤ P := Ideal.span_le.mpr (by
    rintro x (hx | ⟨q, rfl⟩)
    · exact (hS x hx).2
    · exact (hW q).2)
  have hLdp : IsSubDPIdeal δ L := by
    apply (span_isSubDPIdeal_iff (by
      rintro x (hx | ⟨q, rfl⟩)
      · exact (hS x hx).2
      · exact (hW q).2)).mpr
    intro n hn x hx
    rcases hx with hx | ⟨q, rfl⟩
    · obtain ⟨m, r, r₀, hm, h₀, hr, rfl⟩ := hx
      rw [δ.dpow_comp hm (hZ r r₀ h₀)]
      exact L.mul_mem_left _ (Ideal.subset_span
        (Or.inl ⟨n * m, r, r₀, Nat.mul_ne_zero hn hm, h₀, hr, rfl⟩))
    · change δ.dpow n (DPPolynomial.dp B q.2.1 q.1 * V q.2.2) ∈ L
      rw [mul_comm (DPPolynomial.dp B q.2.1 q.1),
        δ.dpow_mul (DPPolynomial.dp_mem_ideal B T I q.2.1 q.1)]
      change V q.2.2 ^ n * (DPPolynomial.dividedPowers γ).dpow n
        (DividedPowerAlgebra.dp B q.2.1 (Finsupp.single q.1 1)) ∈ L
      rw [DPPolynomial.dividedPowers_dpow_dp γ n q.2.1.ne_zero]
      have hmem : DPPolynomial.dp B (n * q.2.1) q.1 * V q.2.2 ∈ L :=
        Ideal.subset_span (Or.inr ⟨(q.1, ⟨n * q.2.1,
          Nat.mul_pos (Nat.pos_of_ne_zero hn) q.2.1.pos⟩, q.2.2), rfl⟩)
      have hp : V q.2.2 ^ n = V q.2.2 ^ (n - 1) * V q.2.2 := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
      rw [hp]
      convert L.mul_mem_left (V q.2.2 ^ (n - 1) * (Nat.uniformBell n q.2.1 : DPPolynomial B T))
        hmem using 1 <;> ring
  have hpos (p : DPPolynomial B T) (hp : p ∈ DPPolynomial.positiveIdeal B T) (t : T) :
      p * V t ∈ L := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact Ideal.subset_span (Or.inr ⟨(q.1, q.2, t), rfl⟩)
    | zero => simp
    | add x y hx hy h₁ h₂ => simpa only [add_mul] using L.add_mem h₁ h₂
    | smul a x hx h => simpa only [smul_eq_mul, mul_assoc] using L.mul_mem_left a h
  let a : DPPolynomial B T →ₐ[B] B := DividedPowerAlgebra.lift (dividedPowersBot B)
    (0 : (T →₀ B) →ₗ[B] B) (fun _ ↦ Ideal.zero_mem _)
  have ha (n : ℕ) (t : T) : a (DPPolynomial.dp B n t) = if n = 0 then 1 else 0 := by
    change DividedPowerAlgebra.lift _ _ _ (DividedPowerAlgebra.dp B n _) = _
    rw [DividedPowerAlgebra.lift_apply_dp]
    change (dividedPowersBot B).dpow n 0 = _
    by_cases hn : n = 0
    · subst n
      simp [(dividedPowersBot B).dpow_zero (Ideal.zero_mem _)]
    · simp [hn, (dividedPowersBot B).dpow_eval_zero hn]
  have hdecomp (p : DPPolynomial B T) :
      p - algebraMap B (DPPolynomial B T) (a p) ∈ DPPolynomial.positiveIdeal B T := by
    let q := Ideal.Quotient.mk (DPPolynomial.positiveIdeal B T)
    have heq : q = (q.comp (algebraMap B (DPPolynomial B T))).comp a.toRingHom := by
      apply DPPolynomial.ringHom_ext_dp
      · ext b
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      · intro n t
        change q (DPPolynomial.dp B n t) = q (algebraMap B (DPPolynomial B T)
          (a (DPPolynomial.dp B n t)))
        rw [ha]
        by_cases hn : n = 0
        · subst n
          simp [DividedPowerAlgebra.dp_zero]
        · rw [if_neg hn, map_zero, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (DPPolynomial.dp_mem_positiveIdeal B T ⟨n, Nat.pos_of_ne_zero hn⟩ t)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub]
    exact sub_eq_zero.mpr (RingHom.congr_fun heq p)
  have haP : Ideal.map a.toRingHom P ≤ I := by
    change Ideal.map a.toRingHom (I.map (algebraMap B (DPPolynomial B T)) ⊔
      DPPolynomial.positiveIdeal B T) ≤ I
    rw [Ideal.map_sup, sup_le_iff]
    constructor
    · rw [Ideal.map_map]
      have hc : a.toRingHom.comp (algebraMap B (DPPolynomial B T)) = RingHom.id B := by
        ext b
        exact a.commutes b
      rw [hc, Ideal.map_id]
    · rw [Ideal.map_le_iff_le_comap, DPPolynomial.positiveIdeal, Ideal.span_le]
      rintro x ⟨q, rfl⟩
      change a (DPPolynomial.dp B q.2 q.1) ∈ I
      rw [ha, if_neg q.2.ne_zero]
      exact I.zero_mem
  let lin : (T →₀ B) →ₗ[B] DPPolynomial B T := Finsupp.linearCombination B V
  have hlin (r : T →₀ B) : lin r =
      Z r (r.sum (fun t b ↦ b * f t)) := by
    simp only [lin, Finsupp.linearCombination_apply, Algebra.smul_def, V, mul_sub,
      Z, Finsupp.sum_sub, map_finsuppSum, map_mul]
  have hreduce (p : DPPolynomial B T) (hp : p ∈ K) : ∃ r, p - lin r ∈ L := by
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨t, rfl⟩ | hx
      · refine ⟨Finsupp.single t 1, ?_⟩
        simp [lin, Finsupp.linearCombination_apply, V]
      · refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact (Ideal.subset_span (Or.inl hx) : x ∈ L)
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy h₁ h₂ =>
      obtain ⟨r, hr⟩ := h₁
      obtain ⟨s, hs⟩ := h₂
      refine ⟨r + s, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact L.add_mem hr hs
    | smul p x hx h =>
      obtain ⟨r, hr⟩ := h
      refine ⟨a p • r, ?_⟩
      have hprod : (p - algebraMap B (DPPolynomial B T) (a p)) * lin r ∈ L := by
        rw [Finsupp.linearCombination_apply, Finsupp.mul_sum]
        exact L.sum_mem fun t _ ↦ by
          change (p - algebraMap B (DPPolynomial B T) (a p)) * (r t • V t) ∈ L
          rw [Algebra.smul_def, mul_left_comm]
          exact L.mul_mem_left _ (hpos _ (hdecomp p) t)
      rw [map_smul, smul_eq_mul, Algebra.smul_def]
      convert L.add_mem (L.mul_mem_left p hr) hprod using 1 <;> ring
  have hKL : K ⊓ P ≤ L := by
    intro p hp
    obtain ⟨r, hr⟩ := hreduce p hp.1
    have hrP : lin r ∈ P := by
      have := P.sub_mem hp.2 (hLP hr)
      simpa only [sub_sub_cancel] using this
    have h₀ : r.sum (fun t b ↦ b * f t) ∈ I := by
      have h := haP (Ideal.mem_map_of_mem a.toRingHom hrP)
      have hcalc : a (lin r) = - r.sum (fun t b ↦ b * f t) := by
        simp only [hlin, Z, map_sub, map_finsuppSum, map_mul, AlgHom.commutes,
          Algebra.algebraMap_self]
        have hX (t : T) : a (DPPolynomial.X B t) = 0 := by
          simpa only [DPPolynomial.dp_one, one_ne_zero, if_false] using ha 1 t
        simp only [hX, mul_zero, Finsupp.sum_fun_zero, zero_sub, RingHom.id_apply]
      change a (lin r) ∈ I at h
      rw [hcalc] at h
      exact I.neg_mem_iff.mp h
    have hmem : lin r ∈ L := by
      rw [hlin, ← δ.dpow_one (hZ r _ h₀)]
      exact Ideal.subset_span (Or.inl ⟨1, r, _, one_ne_zero, h₀, rfl, rfl⟩)
    simpa only [sub_add_cancel] using L.add_mem hr hmem
  have heq : K ⊓ P = L := le_antisymm hKL (le_inf hLK hLP)
  change IsSubDPIdeal δ (K ⊓ P)
  rw [heq]
  exact hLdp

/-- For generators of an ideal over the base divided-power ideal, the kernel of the canonical
presentation map to a universal envelope is spanned by the variable and positive divided-power
coefficient relations. -/
theorem presentationMap_kernel
    {B : Type u} [CommRing B] {I J : Ideal B} (γ : DividedPowers I)
    (hIJ : Ideal.map (RingHom.id B) I ≤ J)
    (E : DividedPowerEnvelope I γ (RingHom.id B) J hIJ)
    (hE : DividedPowerEnvelope.IsUniversal γ (RingHom.id B) hIJ E)
    {T : Type v} (f : T → B) (hf : ∀ t, f t ∈ J)
    (hgen : J = I + Ideal.span (Set.range f)) :
    RingHom.ker (presentationMap γ hIJ E f hf).toRingHom =
      Ideal.span (presentationRelations γ f) := by
  classical
  let K := Ideal.span (presentationRelations γ f)
  let P := DPPolynomial.ideal B T I
  let δ := DPPolynomial.dividedPowers (ι := T) γ
  let q := Ideal.Quotient.mk K
  let ε := Quotient.dividedPowers δ (presentationRelations_isSubDPIdeal γ f)
  have hq : IsDPMorphism δ ε q :=
    Quotient.isDPMorphism δ (presentationRelations_isSubDPIdeal γ f)
  let φ := q.comp (algebraMap B (DPPolynomial B T))
  have hφ : IsDPMorphism γ ε φ :=
    hq.comp ε (DPPolynomial.dividedPowers_algebraMap_isDPMorphism (ι := T) γ)
  have hX (t : T) : q (DPPolynomial.X B t) = φ (f t) := by
    apply sub_eq_zero.mp
    change q (DPPolynomial.X B t) - q (algebraMap B (DPPolynomial B T) (f t)) = 0
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (presentationRelations_variable_mem γ f t)
  have hφJ : Ideal.map φ J ≤ P.map q := by
    rw [Ideal.map_le_iff_le_comap, hgen, Ideal.add_eq_sup, sup_le_iff]
    constructor
    · intro b hb
      exact Ideal.mem_map_of_mem q (DPPolynomial.algebraMap_mem_ideal B T I hb)
    · rw [Ideal.span_le]
      rintro b ⟨t, rfl⟩
      change φ (f t) ∈ P.map q
      rw [← hX]
      exact Ideal.mem_map_of_mem q (DPPolynomial.X_mem_ideal B T I t)
  obtain ⟨ψ, hψDP, hψ⟩ := IsUniversal.exists_lift γ hIJ E hE ε φ hφ hφJ
  let g := presentationMap γ hIJ E f hf
  have hgbase : g.toRingHom.comp (algebraMap B (DPPolynomial B T)) = E.toD :=
    (presentationMap_comp_algebraMap γ hIJ E f hf).trans
      (E.base_toD.trans (RingHom.comp_id _))
  have hcompDP : IsDPMorphism δ ε (ψ.comp g.toRingHom) :=
    hψDP.comp ε g.isDPMorphism
  have hcomp : ψ.comp g.toRingHom = q := by
    apply DPPolynomial.ringHom_ext_dp
    · rw [RingHom.comp_assoc, hgbase]
      exact hψ
    · intro n t
      have hx : ψ (g (DPPolynomial.X B t)) = q (DPPolynomial.X B t) := by
        rw [presentationMap_apply_X]
        exact (RingHom.congr_fun hψ (f t)).trans (hX t).symm
      rw [← DPPolynomial.dividedPowers_dpow_X γ n t,
        hcompDP.map_dpow (DPPolynomial.X_mem_ideal B T I t),
        hq.map_dpow (DPPolynomial.X_mem_ideal B T I t)]
      exact congrArg (ε.dpow n) hx
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← RingHom.congr_fun hcomp x, RingHom.comp_apply,
      RingHom.mem_ker.mp hx, map_zero]
  · exact presentationRelations_le_ker γ hIJ E f hf

end DividedPowerEnvelope
