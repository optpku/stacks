module

public import Mathlib.RingTheory.Smooth.Basic
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Smooth lifting across locally nilpotent ideals

This leaf owns the AlgHom-level lifting statement.  The neighboring
`RingHom.QuotientLift.Smooth` leaf owns packaged quotient-lift data; that
`Nonempty` package is intentionally not used as the public interface here,
because the lifting theorem has a prescribed source map as input.
-/

universe u v w

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} {A : Type w}
variable [CommRing R] [CommRing S] [CommRing A]
variable [Algebra R S] [Algebra R A] [Smooth R S]

/-- Lemma 10.138.17: a smooth algebra lifts every map across a locally nilpotent quotient.

The ideal and its local-nilpotence proof stay explicit because they are the concrete extension
being lifted, rather than ambient canonical instances. -/
@[stacks 07K4 "AlgHom lifting across a locally nilpotent ideal"]
theorem exists_lift_of_quotient_by_isLocallyNilpotent
    (I : Ideal A) (hI : I.IsLocallyNilpotent) (f : S →ₐ[R] A ⧸ I) :
    ∃ f' : S →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp f' = f := by
  classical
  obtain ⟨n, p, hp, hK⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  choose a ha using fun j : Fin n ↦ Ideal.Quotient.mk_surjective (f (p (MvPolynomial.X j)))
  let φ : MvPolynomial (Fin n) R →ₐ[R] A := MvPolynomial.aeval a
  have hφ : (Ideal.Quotient.mkₐ R I).comp φ = f.comp p := by
    ext j
    simpa [φ] using ha j
  let K := RingHom.ker p.toRingHom
  let J : Ideal A := K.map φ.toRingHom
  have hJI : J ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change φ q ∈ I
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    have he := AlgHom.congr_fun hφ q
    change Ideal.Quotient.mk I (φ q) = f (p q) at he
    rw [show p q = 0 from hq, map_zero] at he
    exact he
  have hnil : IsNilpotent J :=
    (hK.map φ.toRingHom).isNilpotent_of_le_locallyNilpotent hJI hI
  let ψ : MvPolynomial (Fin n) R →ₐ[R] A ⧸ J := (Ideal.Quotient.mkₐ R J).comp φ
  have hψ : K ≤ RingHom.ker ψ.toRingHom := by
    intro q hq
    change Ideal.Quotient.mk J (φ q) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hq)
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  let g : S →ₐ[R] A ⧸ J := (Ideal.Quotient.liftₐ K ψ hψ).comp e.symm.toAlgHom
  have hgp : g.comp p = ψ := by
    apply AlgHom.ext
    intro q
    change (Ideal.Quotient.liftₐ K ψ hψ) (e.symm (p q)) = ψ q
    have he : e.symm (p q) = Ideal.Quotient.mk K q := by
      change e.symm (e (Ideal.Quotient.mk K q)) = _
      exact e.symm_apply_apply _
    rw [he]
    rfl
  let π : A ⧸ J →ₐ[R] A ⧸ I := Ideal.Quotient.factorₐ R hJI
  have hπg : π.comp g = f := by
    apply (AlgHom.cancel_right hp).mp
    rw [AlgHom.comp_assoc, hgp]
    exact hφ
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.exists_lift J hnil g
  refine ⟨l, ?_⟩
  calc
    (Ideal.Quotient.mkₐ R I).comp l = π.comp ((Ideal.Quotient.mkₐ R J).comp l) := rfl
    _ = π.comp g := by rw [hl]
    _ = f := hπg

/-- A lift of the prescribed map across a locally nilpotent ideal, selected from the
proved lifting theorem. Its reduction is specified by `comp_liftOfLocallyNilpotent`. -/
noncomputable def liftOfLocallyNilpotent
    (I : Ideal A) (hI : I.IsLocallyNilpotent) (f : S →ₐ[R] A ⧸ I) : S →ₐ[R] A :=
  (exists_lift_of_quotient_by_isLocallyNilpotent I hI f).choose

@[simp]
theorem comp_liftOfLocallyNilpotent
    (I : Ideal A) (hI : I.IsLocallyNilpotent) (f : S →ₐ[R] A ⧸ I) :
    (Ideal.Quotient.mkₐ R I).comp (liftOfLocallyNilpotent I hI f) = f :=
  (exists_lift_of_quotient_by_isLocallyNilpotent I hI f).choose_spec

@[simp]
theorem mk_liftOfLocallyNilpotent
    (I : Ideal A) (hI : I.IsLocallyNilpotent) (f : S →ₐ[R] A ⧸ I) (s : S) :
    Ideal.Quotient.mk I (liftOfLocallyNilpotent I hI f s) = f s :=
  AlgHom.congr_fun (comp_liftOfLocallyNilpotent I hI f) s

/-- For a formally unramified smooth algebra, the specified lift is unique even when
the ideal is only locally nilpotent. Finitely many generator differences suffice. -/
theorem liftOfLocallyNilpotent_unique [Algebra.FormallyUnramified R S]
    (I : Ideal A) (hI : I.IsLocallyNilpotent) (f : S →ₐ[R] A ⧸ I)
    (g : S →ₐ[R] A) (hg : (Ideal.Quotient.mkₐ R I).comp g = f) :
    g = liftOfLocallyNilpotent I hI f := by
  classical
  let l := liftOfLocallyNilpotent I hI f
  obtain ⟨n, p, hp, _⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let d : Fin n → A := fun j ↦ g (p (MvPolynomial.X j)) - l (p (MvPolynomial.X j))
  let J : Ideal A := Ideal.span (Set.range d)
  have hJI : J ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mk I (g (p (MvPolynomial.X j)) - l (p (MvPolynomial.X j))) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((AlgHom.congr_fun hg _).trans
      (mk_liftOfLocallyNilpotent I hI f _).symm)
  have hJfg : J.FG := ⟨Finset.univ.image d, by simp [J]⟩
  have hnil : IsNilpotent J := hJfg.isNilpotent_of_le_locallyNilpotent hJI hI
  apply Algebra.FormallyUnramified.lift_unique J hnil
  apply (AlgHom.cancel_right hp).mp
  ext j
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk J (g (p (MvPolynomial.X j))) -
    Ideal.Quotient.mk J (l (p (MvPolynomial.X j))) = 0
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)

section Surjective

variable {B : Type*} [CommRing B] [Algebra R B]

/-- Lift a prescribed map through a surjection with locally nilpotent kernel. -/
noncomputable def liftOfSurjectiveOfLocallyNilpotent
    (f : S →ₐ[R] B) (q : A →ₐ[R] B) (hq : Function.Surjective q)
    (hker : (RingHom.ker q.toRingHom).IsLocallyNilpotent) : S →ₐ[R] A :=
  liftOfLocallyNilpotent _ hker
    ((Ideal.quotientKerAlgEquivOfSurjective hq).symm.toAlgHom.comp f)

@[simp]
theorem comp_liftOfSurjectiveOfLocallyNilpotent
    (f : S →ₐ[R] B) (q : A →ₐ[R] B) (hq : Function.Surjective q)
    (hker : (RingHom.ker q.toRingHom).IsLocallyNilpotent) :
    q.comp (liftOfSurjectiveOfLocallyNilpotent f q hq hker) = f := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  change q.comp (liftOfLocallyNilpotent _ hker (e.symm.toAlgHom.comp f)) = f
  calc
    _ = e.toAlgHom.comp ((Ideal.Quotient.mkₐ R (RingHom.ker q.toRingHom)).comp
        (liftOfLocallyNilpotent _ hker (e.symm.toAlgHom.comp f))) := rfl
    _ = e.toAlgHom.comp (e.symm.toAlgHom.comp f) := by
      rw [comp_liftOfLocallyNilpotent]
    _ = f := by
      ext s
      exact e.apply_symm_apply _

/-- For an étale source algebra, the lift through a surjection with locally
nilpotent kernel is the unique lift of the prescribed map. -/
theorem liftOfSurjectiveOfLocallyNilpotent_unique [Algebra.FormallyUnramified R S]
    (f : S →ₐ[R] B) (q : A →ₐ[R] B) (hq : Function.Surjective q)
    (hker : (RingHom.ker q.toRingHom).IsLocallyNilpotent)
    (g : S →ₐ[R] A) (hg : q.comp g = f) :
    g = liftOfSurjectiveOfLocallyNilpotent f q hq hker := by
  apply liftOfLocallyNilpotent_unique
  ext s
  apply (Ideal.quotientKerAlgEquivOfSurjective hq).injective
  change q (g s) =
    (Ideal.quotientKerAlgEquivOfSurjective hq)
      ((Ideal.quotientKerAlgEquivOfSurjective hq).symm (f s))
  rw [AlgEquiv.apply_symm_apply]
  exact AlgHom.congr_fun hg s

end Surjective

end Algebra.Smooth
