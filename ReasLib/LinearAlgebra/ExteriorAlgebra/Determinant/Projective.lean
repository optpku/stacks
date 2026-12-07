module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.FlatBaseChange
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section

/-!
# Determinant of a finite free module

The annihilator determinant is explicitly trivialized by the top exterior basis vector.
This comparison includes the empty basis and the zero ring.
-/

noncomputable section

open scoped TensorProduct
open Set.powersetCard

namespace Module.Determinant

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [LinearOrder I] (b : Module.Basis I R M)

/-- Exterior basis vectors with overlapping supports multiply to zero. -/
theorem exteriorBasis_mul_eq_zero (s t : Finset I) (h : ¬Disjoint s t) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t = 0 := by
  exact ExteriorAlgebra.basis_mul_of_not_disjoint b (ofCard (s := s) rfl)
    (ofCard (s := t) rfl) h

/-- Exterior basis vectors with disjoint supports multiply with the shuffle sign. -/
theorem exteriorBasis_mul (s t : Finset I) (h : Disjoint s t) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      (permOfDisjoint (s := ofCard (s := s) rfl) (t := ofCard (s := t) rfl) h).sign •
        b.ExteriorAlgebra (s.disjUnion t h) := by
  exact ExteriorAlgebra.basis_mul_of_disjoint b (ofCard (s := s) rfl)
    (ofCard (s := t) rfl) h

/-- A singleton exterior basis vector is the corresponding degree-one generator. -/
theorem exteriorBasis_singleton (i : I) :
    b.ExteriorAlgebra {i} = ExteriorAlgebra.ι R (b i) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton i)]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
  congr 2
  exact Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)

variable [Fintype I]

/-- The top exterior basis vector belongs to the annihilator determinant. -/
theorem exteriorBasis_univ_mem :
    b.ExteriorAlgebra Finset.univ ∈ submodule R M := by
  apply (Submodule.mem_iInf _).mpr
  intro m
  change ExteriorAlgebra.ι R m * b.ExteriorAlgebra Finset.univ = 0
  rw [← b.sum_repr m, map_sum, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul, smul_mul_assoc, ← exteriorBasis_singleton b]
  rw [exteriorBasis_mul_eq_zero b _ _ (by simp), smul_zero]

/-- Multiplication by a missing basis generator detects the corresponding coefficient. -/
theorem exteriorBasis_repr_mul_singleton (i : I) (s : Finset I) (hi : i ∉ s)
    (x : ExteriorAlgebra R M) :
    b.ExteriorAlgebra.repr (b.ExteriorAlgebra {i} * x) (insert i s) =
      (permOfDisjoint (s := ofCard (s := ({i} : Finset I)) rfl)
        (t := ofCard (s := s) rfl) (Finset.disjoint_singleton_left.mpr hi)).sign •
        b.ExteriorAlgebra.repr x s := by
  classical
  change b.ExteriorAlgebra.coord (insert i s) (b.ExteriorAlgebra {i} * x) = _
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  rw [Finset.sum_eq_single s]
  · rw [exteriorBasis_mul b _ _ (Finset.disjoint_singleton_left.mpr hi)]
    simp [Finset.disjUnion_eq_union, Module.Basis.coord_apply]
  · intro t ht hts
    by_cases hit : Disjoint ({i} : Finset I) t
    · rw [exteriorBasis_mul b _ _ hit]
      have hne : ({i} : Finset I).disjUnion t hit ≠ insert i s := by
        intro h
        apply hts
        ext j
        by_cases hji : j = i
        · subst j
          simp [hi, Finset.disjoint_singleton_left.mp hit]
        · simpa [Finset.mem_disjUnion, hji] using congrArg (j ∈ ·) h
      have hne' : insert i t ≠ insert i s := by simpa using hne
      simp [Module.Basis.coord_apply, Ne.symm hne']
    · rw [exteriorBasis_mul_eq_zero b _ _ hit]
      simp
  · simp

/-- Only the top exterior coefficient can occur in an annihilator element. -/
theorem exteriorBasis_repr_eq_zero (x : submodule R M) (s : Finset I)
    (hs : s ≠ Finset.univ) :
    b.ExteriorAlgebra.repr (x : ExteriorAlgebra R M) s = 0 := by
  classical
  have hex : ∃ i, i ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨i, hi⟩ := hex
  have hx : ExteriorAlgebra.ι R (b i) * (x : ExteriorAlgebra R M) = 0 :=
    (Submodule.mem_iInf _).mp x.property (b i)
  rw [← exteriorBasis_singleton b] at hx
  have h := exteriorBasis_repr_mul_singleton b i s hi (x : ExteriorAlgebra R M)
  rw [hx, map_zero, Finsupp.zero_apply] at h
  exact (smul_eq_zero_iff_eq _).mp h.symm

/-- Scalar multiplication of the top exterior basis vector, with its annihilator proof. -/
def basisToDeterminant : R →ₗ[R] submodule R M :=
  (LinearMap.toSpanSingleton R (ExteriorAlgebra R M)
    (b.ExteriorAlgebra Finset.univ)).codRestrict (submodule R M)
      (fun r ↦ (submodule R M).smul_mem r (exteriorBasis_univ_mem b))

/-- The top exterior coefficient of an annihilator element. -/
def basisFromDeterminant : submodule R M →ₗ[R] R :=
  (b.ExteriorAlgebra.coord Finset.univ).comp (ι R M)

@[simp]
theorem basisFromDeterminant_toDeterminant (r : R) :
    basisFromDeterminant b (basisToDeterminant b r) = r := by
  simp [basisFromDeterminant, basisToDeterminant, Module.Basis.coord_apply]

@[simp]
theorem basisToDeterminant_fromDeterminant (x : submodule R M) :
    basisToDeterminant b (basisFromDeterminant b x) = x := by
  apply Subtype.ext
  apply b.ExteriorAlgebra.repr.injective
  ext s
  by_cases hs : s = Finset.univ
  · subst s
    simp [basisToDeterminant, basisFromDeterminant, Module.Basis.coord_apply]
  · simp [basisToDeterminant, basisFromDeterminant, Module.Basis.coord_apply,
      hs, exteriorBasis_repr_eq_zero b x s hs]

/-- In a finite free module, retaining just the top exterior basis coefficient lands in
the determinant.  This identifies the diagonal degree operator with the existing explicit
basis trivialization, without an existence or bijectivity certificate. -/
theorem exteriorBasis_topProjection :
    b.ExteriorAlgebra.constr R
        (fun s => if s = Finset.univ then b.ExteriorAlgebra s else 0) =
      (ι R M).comp ((basisToDeterminant b).comp
        (b.ExteriorAlgebra.coord Finset.univ)) := by
  classical
  apply b.ExteriorAlgebra.ext
  intro s
  by_cases hs : s = Finset.univ
  · subst s
    simp [basisToDeterminant, Module.Basis.coord_apply]
  · simp [hs, basisToDeterminant, Module.Basis.coord_apply, Ne.symm hs]

/-- Explicit trivialization of the annihilator determinant by a finite ordered basis.
The inverse sends a scalar to that scalar times the top exterior basis vector. -/
def basisEquiv : submodule R M ≃ₗ[R] R :=
  LinearEquiv.ofLinear (basisFromDeterminant b) (basisToDeterminant b)
    (LinearMap.ext (basisFromDeterminant_toDeterminant b))
    (LinearMap.ext (basisToDeterminant_fromDeterminant b))

@[simp]
theorem basisEquiv_apply (x : submodule R M) :
    basisEquiv b x = b.ExteriorAlgebra.repr (x : ExteriorAlgebra R M) Finset.univ := rfl

@[simp]
theorem basisEquiv_symm_coe (r : R) :
    ((basisEquiv b).symm r : ExteriorAlgebra R M) =
      r • b.ExteriorAlgebra Finset.univ := rfl

include b in
/-- The canonical determinant contraction is bijective for a module with a finite basis. -/
theorem contractLeft_bijective_of_basis :
    Function.Bijective (contractLeft R (submodule R M)) := by
  letI : Module.Invertible R (submodule R M) := Module.Invertible.congr (basisEquiv b).symm
  exact Module.Invertible.bijective

/-- Finite free modules have bijective canonical determinant contraction.  This does not
install a competing invertibility instance. -/
theorem contractLeft_bijective_of_free [Module.Free R M] [Module.Finite R M] :
    Function.Bijective (contractLeft R (submodule R M)) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    letI := h
    letI := Module.subsingleton R
      (TensorProduct R (Module.Dual R (submodule R M)) (submodule R M))
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun r ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr h =>
    letI := h
    exact contractLeft_bijective_of_basis (Module.finBasis R M)

/-- The annihilator determinant of a finite projective module is finite projective.
The proof uses the existing determinant localization map and the explicit finite-basis
trivialization.  It does not use invertibility or a principal-minor projection. -/
theorem finite_projective [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (submodule R M) ∧ Module.Projective R (submodule R M) := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let s : Set R := {r | Module.Free (Localization.Away r) (LocalizedModule.Away r M)}
  have hs : Ideal.span s = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) h
    letI := hP
    letI : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) :=
      Module.free_of_flat_of_isLocalRing
    obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P)
    exact hr (hle (Ideal.subset_span (show r ∈ s from hfree)))
  have hlocal (r : s) : Nonempty
      (LocalizedModule.Away r.val (submodule R M) ≃ₗ[Localization.Away r.val]
        Localization.Away r.val) := by
    let A := Localization.Away r.val
    let N := LocalizedModule.Away r.val M
    let f := LocalizedModule.mkLinearMap (Submonoid.powers r.val) M
    letI : Algebra R (ExteriorAlgebra A N) :=
      Algebra.compHom (ExteriorAlgebra A N) (algebraMap R A)
    letI : IsScalarTower R A (ExteriorAlgebra A N) :=
      IsScalarTower.of_algebraMap_eq' rfl
    letI : Module.Free A N := r.property
    let d := determinantLocalizationMap (A := A) (Submonoid.powers r.val) f
    letI := determinantLocalizationMap_isLocalizedModule (A := A) (Submonoid.powers r.val) f
    let e : LocalizedModule.Away r.val (submodule R M) ≃ₗ[A] submodule A N :=
      (IsLocalizedModule.iso (Submonoid.powers r.val) d).extendScalarsOfIsLocalization
        (Submonoid.powers r.val) A
    have he : Nonempty (submodule A N ≃ₗ[A] A) := by
      cases subsingleton_or_nontrivial A with
      | inl h =>
        letI := h
        letI := Module.subsingleton A (submodule A N)
        exact ⟨LinearEquiv.ofSubsingleton (R := A) (submodule A N) A⟩
      | inr h =>
        letI := h
        exact ⟨basisEquiv (Module.finBasis A N)⟩
    obtain ⟨e'⟩ := he
    exact ⟨e.trans e'⟩
  letI : Module.FinitePresentation R (submodule R M) := by
    refine Module.FinitePresentation.of_localizationSpan s hs fun r => ?_
    obtain ⟨e⟩ := hlocal r
    letI := Module.Free.of_equiv e.symm
    letI := Module.Finite.equiv e.symm
    exact Module.finitePresentation_of_projective _ _
  have hflat : Module.Flat R (submodule R M) := by
    refine Module.flat_of_localized_span R (submodule R M) s hs fun r => ?_
    obtain ⟨e⟩ := hlocal r
    letI := Module.Free.of_equiv e.symm
    exact (Module.flat_iff_of_isLocalization (Localization.Away r.val)
      (Submonoid.powers r.val) (LocalizedModule.Away r.val (submodule R M))).mp inferInstance
  exact ⟨inferInstance, @Module.Flat.projective_of_finitePresentation R (submodule R M)
    _ _ _ hflat inferInstance⟩

end Module.Determinant
