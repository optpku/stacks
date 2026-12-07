module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Projective
public import ReasLib.LinearAlgebra.Determinant.Projective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Determinant projections from split finite-free presentations

The annihilator and its universal property remain in `Basic`; the finite-basis API is
supplied by its existing owner.  The projection below is a finite
principal-minor formula, with no inverse chosen from a bijectivity assertion.
-/

@[expose] public section

noncomputable section

universe u v

namespace Module.Determinant

open scoped Module.Determinant

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The sum of the principal minors of a given size.  These are the coefficients of
`det (1 + t • q)`, with no choice of roots or rank strata. -/
def principalMinorSum (n : ℕ) (q : Module.End R (Fin n → R)) (k : ℕ) : R :=
  ∑ s : Finset (Fin n), if s.card = k then
    Matrix.det (fun a b : ↥s => q (Pi.single b.val 1) a.val) else 0

/-- The principal-minor formula is a coefficient of the determinant polynomial.
This permits changes of coordinates and scalar extension to be handled by the existing
matrix determinant API. -/
theorem principalMinorSum_eq_coeff (n : ℕ) (q : Module.End R (Fin n → R)) (k : ℕ) :
    principalMinorSum n q k =
      (Matrix.det (1 + (Polynomial.X : Polynomial R) •
        Matrix.map (fun i j => q (Pi.single j 1) i) Polynomial.C)).coeff k := by
  classical
  rw [principalMinorSum, Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp [Finset.mem_powersetCard]

/-- Principal-minor sums satisfy the rectangular determinant identity.  In particular,
they can be compared across different finite free ambient modules. -/
theorem principalMinorSum_comp_comm (m n k : ℕ)
    (a : (Fin m → R) →ₗ[R] (Fin n → R))
    (b : (Fin n → R) →ₗ[R] (Fin m → R)) :
    principalMinorSum n (a.comp b) k = principalMinorSum m (b.comp a) k := by
  classical
  rw [principalMinorSum_eq_coeff, principalMinorSum_eq_coeff]
  change (Matrix.det (1 + (Polynomial.X : Polynomial R) •
    (LinearMap.toMatrix' (a.comp b)).map Polynomial.C)).coeff k =
    (Matrix.det (1 + (Polynomial.X : Polynomial R) •
    (LinearMap.toMatrix' (b.comp a)).map Polynomial.C)).coeff k
  simp only [LinearMap.toMatrix'_comp, Matrix.map_mul]
  have h := Matrix.det_one_add_mul_comm
    ((Polynomial.X : Polynomial R) • (LinearMap.toMatrix' a).map Polynomial.C)
    ((LinearMap.toMatrix' b).map Polynomial.C)
  exact congrArg (fun p : Polynomial R => p.coeff k)
    (by simpa only [Matrix.smul_mul, Matrix.mul_smul] using h)

/-- The weights commute with scalar extension whenever the matrix entries do.
In particular this applies to localization of a split finite free presentation. -/
theorem principalMinorSum_map {A : Type*} [CommRing A] (f : R →+* A)
    (n k : ℕ) (q : Module.End R (Fin n → R)) (q' : Module.End A (Fin n → A))
    (h : ∀ i j, f (q (Pi.single j 1) i) = q' (Pi.single j 1) i) :
    f (principalMinorSum n q k) = principalMinorSum n q' k := by
  classical
  unfold principalMinorSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  split_ifs with hk
  · rw [RingHom.map_det]
    congr 1
    ext i j
    exact h i.val j.val
  · exact map_zero f

/-- The constant coefficient includes the empty minor, also over the zero ring. -/
@[simp]
theorem principalMinorSum_degree_zero (n : ℕ) (q : Module.End R (Fin n → R)) :
    principalMinorSum n q 0 = 1 := by
  classical
  simp [principalMinorSum, Finset.card_eq_zero]

/-- There are no principal minors larger than the ambient free rank. -/
theorem principalMinorSum_eq_zero_of_rank_lt (n k : ℕ)
    (q : Module.End R (Fin n → R)) (h : n < k) :
    principalMinorSum n q k = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro s hs
  have hne : s.card ≠ k := by
    have hle : s.card ≤ n := by simpa using Finset.card_le_univ s
    omega
  simp [hne]

/-- For the zero complementary endomorphism only the empty minor survives. -/
@[simp]
theorem principalMinorSum_zero_end (n k : ℕ) :
    principalMinorSum (R := R) n 0 k = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro s hs
    by_cases hsk : s.card = k
    · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      letI : Nonempty ↥s := ⟨⟨i, hi⟩⟩
      simp only [if_pos hsk, LinearMap.zero_apply, Pi.zero_apply]
      change Matrix.det (0 : Matrix ↥s ↥s R) = 0
      exact Matrix.det_zero
    · simp [hsk]

/-- For the identity endomorphism every principal minor is one. -/
theorem principalMinorSum_id_end (n k : ℕ) :
    principalMinorSum (R := R) n LinearMap.id k = (n.choose k : R) := by
  classical
  have hm (s : Finset (Fin n)) :
      (fun a b : ↥s => (LinearMap.id : Module.End R (Fin n → R))
        (Pi.single b.val 1) a.val) = (1 : Matrix ↥s ↥s R) := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp
    · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp [Matrix.one_apply, Pi.single_apply, hab, hval, Ne.symm hval]
  unfold principalMinorSum
  simp_rw [hm, Matrix.det_one]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => s.card = k) =
      Finset.univ.powersetCard k := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [hset]
  simp [Finset.card_powersetCard]

/-- The complementary operator kills the given section.  This uses only the split
equation, without choosing a basis adapted to the projective summand. -/
theorem presentation_complement_comp_iota [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) :
    (LinearMap.id - p.iota.comp p.pi).comp p.iota = 0 := by
  have hp (x : M) : p.pi (p.iota x) = x :=
    DFunLike.congr_fun p.pi_comp_iota x
  ext x i
  simp [hp]

/-- The complementary operator of a split presentation is idempotent. -/
theorem presentation_complement_idempotent [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) :
    (LinearMap.id - p.iota.comp p.pi).comp (LinearMap.id - p.iota.comp p.pi) =
      LinearMap.id - p.iota.comp p.pi := by
  have hp (x : M) : p.pi (p.iota x) = x :=
    DFunLike.congr_fun p.pi_comp_iota x
  ext x i
  simp [map_sub, hp]

/-- The principal-minor degree operator with zero complement is the explicit top
coefficient projection.  This is the free, full-rank case of the projector calculation. -/
theorem principalMinor_zero_end_topProjection (n : ℕ) :
    let b := (Pi.basisFun R (Fin n)).ExteriorAlgebra
    b.constr R (fun s => principalMinorSum (R := R) n 0 (n - s.card) • b s) =
      (ι R (Fin n → R)).comp
        ((basisToDeterminant (Pi.basisFun R (Fin n))).comp (b.coord Finset.univ)) := by
  classical
  dsimp only
  rw [← exteriorBasis_topProjection]
  congr 1
  funext s
  by_cases hs : s = Finset.univ
  · subst s
    simp
  · have hlt : s.card < n := by
      have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
      simpa using h
    simp [hs, Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)]

/-- The degree projector associated to a split finite-free presentation.  On a free exterior
monomial of degree `k`, multiply by the sum of the `(n - k)`-principal minors of the
complementary idempotent.  Transport this operator along the given section and retraction. -/
def projectorOfPresentation [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  let b := (Pi.basisFun R (Fin p.rank)).ExteriorAlgebra
  let q := LinearMap.id - p.iota.comp p.pi
  (ExteriorAlgebra.map p.pi).toLinearMap.comp
    ((b.constr R (fun s => principalMinorSum p.rank q (p.rank - s.card) • b s)).comp
      (ExteriorAlgebra.map p.iota).toLinearMap)

/-- The explicit principal-minor operator is annihilated by each degree-one action. -/
theorem action_comp_projectorOfPresentation [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) (m : M) :
    (action R M m).comp (projectorOfPresentation p) = 0 := sorry

/-- The principal-minor projector takes values in the annihilator of the degree-one generators.
Locally, if `M` has rank `r`, the complementary idempotent has rank `n - r`, so the
coefficient in every degree below `r` is zero; higher exterior degrees of `M` vanish. -/
theorem projectorOfPresentation_mem [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) (x : ExteriorAlgebra R M) :
    projectorOfPresentation p x ∈ det[R](M) := by
  apply (mem_iff _).mpr
  intro m
  exact DFunLike.congr_fun (action_comp_projectorOfPresentation p m) x

/-- The principal-minor projector fixes the determinant.  In local rank `r`, the coefficient
of the degree `r` part is the unique top principal-minor coefficient of the complementary
idempotent, namely one. -/
theorem projectorOfPresentation_eq_self [Module.Finite R M] [Module.Projective R M]
    (p : LinearMap.SplitFreePresentation R M) (x : det[R](M)) :
    projectorOfPresentation p (x : ExteriorAlgebra R M) = x := sorry

/-- The projector is independent of the split finite-free presentation.  It is the projection
onto the top exterior degree on each rank stratum. -/
theorem projectorOfPresentation_independent [Module.Finite R M] [Module.Projective R M]
    (p q : LinearMap.SplitFreePresentation R M) :
    projectorOfPresentation p = projectorOfPresentation q := sorry

variable (R M)

/-- An explicit retraction onto the determinant, computed with the existing split-free
presentation owner.  Its function is the principal-minor formula, not a section selected from
an assertion that the determinant inclusion splits. -/
def projection [Module.Finite R M] [Module.Projective R M] :
    ExteriorAlgebra R M →ₗ[R] det[R](M) :=
  (projectorOfPresentation (LinearMap.splitFreePresentation R M)).codRestrict det[R](M)
    (projectorOfPresentation_mem (LinearMap.splitFreePresentation R M))

/-- The explicit projection is a retraction of the determinant inclusion. -/
@[simp]
theorem projection_ι [Module.Finite R M] [Module.Projective R M] (x : det[R](M)) :
    projection R M (ι R M x) = x := by
  apply Subtype.ext
  exact projectorOfPresentation_eq_self (LinearMap.splitFreePresentation R M) x


end Module.Determinant
