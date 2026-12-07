module

public import Mathlib.RingTheory.Smooth.Kaehler
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Conormal maps of formally smooth quotients

This leaf records the presentation-independent consequence of formal
smoothness for a surjective algebra map: its conormal-to-Kaehler map splits.
The source algebra need not itself be formally smooth.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace KaehlerDifferential.Conormal

variable {R : Type u} {P : Type v} {S : Type w}
variable [CommRing R] [CommRing P] [CommRing S]
variable [Algebra R P] [Algebra R S] [Algebra P S] [IsScalarTower R P S]

/-- Lemma 10.131.10, tag `02HP`: an `R`-algebra section of a surjective presentation gives a
linear retraction of its canonical conormal map. -/
@[stacks 02HP "split conormal map of an algebra section"]
theorem has_retraction_of_section
    (sectionMap : S →ₐ[R] P)
    (hsection : (IsScalarTower.toAlgHom R P S).comp sectionMap = AlgHom.id R S) :
    ∃ retraction : S ⊗[P] Ω[P⁄R] →ₗ[P] (RingHom.ker (algebraMap P S)).Cotangent,
      retraction.comp (kerCotangentToTensor R P S) = LinearMap.id := by
  have hPS : Function.Surjective (algebraMap P S) := by
    intro s
    refine ⟨sectionMap s, ?_⟩
    simpa using AlgHom.congr_fun hsection s
  let sectionSquare : S →ₐ[R] P ⧸ RingHom.ker (algebraMap P S) ^ 2 :=
    (Ideal.Quotient.mkₐ R _).comp sectionMap
  have hsectionSquare :
      (IsScalarTower.toAlgHom R P S).kerSquareLift.comp sectionSquare =
        AlgHom.id R S := by
    ext s
    change algebraMap P S (sectionMap s) = s
    simpa using AlgHom.congr_fun hsection s
  let retraction :=
    (retractionKerCotangentToTensorEquivSection (R := R) hPS).symm
      ⟨sectionSquare, hsectionSquare⟩
  exact ⟨retraction.1, retraction.2⟩

/-- Tag `00TU`: for a surjective presentation of a formally smooth algebra,
the conormal map admits a linear retraction. -/
@[stacks 00TU "formally smooth conormal retraction"]
theorem has_retraction_of_formallySmooth
    [Algebra.FormallySmooth R S]
    (hPS : Function.Surjective (algebraMap P S)) :
    ∃ l : S ⊗[P] Ω[P⁄R] →ₗ[P] (RingHom.ker (algebraMap P S)).Cotangent,
      l.comp (kerCotangentToTensor R P S) = LinearMap.id := by
  let f := IsScalarTower.toAlgHom R P S
  have hkerSquareLift : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hPS
  have hkerSquare : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  have hnilpotent : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) :=
    ⟨2, hkerSquare⟩
  let sectionSquare : S →ₐ[R] P ⧸ RingHom.ker (algebraMap P S) ^ 2 :=
    Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id R S) f.kerSquareLift hkerSquareLift hnilpotent
  have hsectionSquare : f.kerSquareLift.comp sectionSquare = AlgHom.id R S := by
    exact Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id R S) f.kerSquareLift hkerSquareLift hnilpotent
  let retraction :=
    (retractionKerCotangentToTensorEquivSection (R := R) hPS).symm
      ⟨sectionSquare, hsectionSquare⟩
  exact ⟨retraction.1, retraction.2⟩

/-- Tag `00TU`: the conormal map of a surjective presentation of a formally
smooth algebra is injective. -/
@[stacks 00TU "formally smooth conormal injectivity"]
theorem injective_of_formallySmooth
    [Algebra.FormallySmooth R S]
    (hPS : Function.Surjective (algebraMap P S)) :
    Function.Injective (kerCotangentToTensor R P S) := by
  obtain ⟨l, hl⟩ :=
    has_retraction_of_formallySmooth (R := R) (P := P) (S := S) hPS
  intro x y hxy
  have h := congr_arg l hxy
  simpa [← LinearMap.comp_apply, hl] using h

/-- For a surjective presentation of a formally étale algebra, the canonical
conormal comparison is bijective. The target algebra may be an arbitrary ring. -/
theorem bijective_of_formallyEtale
    [Algebra.FormallyEtale R S]
    (hPS : Function.Surjective (algebraMap P S)) :
    Function.Bijective (kerCotangentToTensor R P S) := by
  refine ⟨injective_of_formallySmooth hPS, ?_⟩
  rw [← LinearMap.range_eq_top, range_kerCotangentToTensor R P S hPS]
  apply top_unique
  intro v _
  change mapBaseChange R P S v = 0
  exact Subsingleton.elim _ _

end KaehlerDifferential.Conormal

namespace KaehlerDifferential.Conormal

section Polynomial

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S ι σ : Type*} [CommRing R] [CommRing S]
variable [Fintype ι] [DecidableEq ι]

/-- Polynomial representatives for both inverse identities of the conormal
map of a displayed polynomial quotient. The first identity is modulo the
relation ideal, and the second is modulo its square. -/
def PolynomialInverse (f : σ → MvPolynomial ι R) (ξ : ι → MvPolynomial ι R) : Prop :=
  (∀ k, ξ k ∈ Ideal.span (Set.range f)) ∧
    (∀ k l, MvPolynomial.pderiv l (ξ k) - (if k = l then 1 else 0) ∈
      Ideal.span (Set.range f)) ∧
    (∀ a, (∑ k, MvPolynomial.pderiv k (f a) * ξ k) - f a ∈
      Ideal.span (Set.range f) ^ 2)

/-- The displayed inverse identities persist under every coefficient map.
This uses the actual images of the relations and inverse representatives. -/
theorem PolynomialInverse.map {f : σ → MvPolynomial ι R}
    {ξ : ι → MvPolynomial ι R} (h : PolynomialInverse f ξ) (g : R →+* S) :
    PolynomialInverse (fun a ↦ MvPolynomial.map g (f a))
      (fun k ↦ MvPolynomial.map g (ξ k)) := by
  classical
  have hI : Ideal.map (MvPolynomial.map g) (Ideal.span (Set.range f)) =
      Ideal.span (Set.range fun a ↦ MvPolynomial.map g (f a)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_, fun a ↦ ?_⟩
  · simpa only [hI] using Ideal.mem_map_of_mem (MvPolynomial.map g) (h.1 k)
  · have hm := Ideal.mem_map_of_mem (MvPolynomial.map g) (h.2.1 k l)
    simpa only [hI, map_sub, apply_ite, map_one, map_zero,
      MvPolynomial.pderiv_map] using hm
  · have hm := Ideal.mem_map_of_mem (MvPolynomial.map g) (h.2.2 a)
    simpa only [Ideal.map_pow, hI, map_sub, map_sum, map_mul,
      MvPolynomial.pderiv_map] using hm

omit [DecidableEq ι] in
private theorem cotangent_mk_sum_mul [Algebra R S]
    (P : Algebra.Presentation R S ι σ) (a : ι → MvPolynomial ι R) (x : ι → P.ker) :
    Algebra.Extension.Cotangent.mk (P := P.toExtension)
        ⟨∑ k, a k * (x k).1,
          Ideal.sum_mem _ (fun k _ ↦ Ideal.mul_mem_left _ _ (x k).2)⟩ =
      ∑ k, MvPolynomial.aeval P.val (a k) • Algebra.Extension.Cotangent.mk (x k) := by
  letI : Algebra P.Ring S := P.algebra
  trans Algebra.Extension.Cotangent.mk (∑ k, a k • x k)
  · congr 1
    ext
    simp
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, ← P.algebraMap_apply, algebraMap_smul]

/-- Formal étaleness gives polynomial representatives of the inverse of the
canonical conormal map for any fixed finite family of algebra generators.
The existence proofs used to select representatives are the proved
surjectivity of that map and of the cotangent quotient. -/
theorem exists_polynomialInverse [Algebra R S] [Algebra.FormallyEtale R S]
    (P : Algebra.Presentation R S ι σ) :
    ∃ ξ : ι → MvPolynomial ι R, PolynomialInverse P.relation ξ := by
  classical
  let E := P.toExtension
  let b := P.cotangentSpaceBasis
  letI : Algebra P.Ring S := P.algebra
  have hcoord (z : E.ker) (j : ι) :
      b.repr (E.cotangentComplex (Algebra.Extension.Cotangent.mk z)) j =
        MvPolynomial.aeval P.val (MvPolynomial.pderiv j z.1) :=
    P.toGenerators.cotangentSpaceBasis_repr_one_tmul z.1 j
  haveI : Algebra.FormallySmooth R E.Ring := by
    change Algebra.FormallySmooth R (MvPolynomial ι R)
    infer_instance
  have hd : Function.Bijective E.cotangentComplex := by
    refine ⟨(E.cotangentComplex_injective_iff).mpr inferInstance, ?_⟩
    rw [← LinearMap.range_eq_top, ← LinearMap.exact_iff.mp E.exact_cotangentComplex_toKaehler]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  choose x hx using fun k ↦ hd.2 (b k)
  choose ξ hξ using fun k ↦ Algebra.Extension.Cotangent.mk_surjective (x k)
  have hξd k : E.cotangentComplex (Algebra.Extension.Cotangent.mk (ξ k)) = b k := by
    rw [hξ k]
    exact hx k
  let l : E.CotangentSpace →ₗ[S] E.Cotangent :=
    b.constr S (fun k ↦ Algebra.Extension.Cotangent.mk (ξ k))
  have hl k : l (b k) = Algebra.Extension.Cotangent.mk (ξ k) := b.constr_basis _ _ _
  have hdl : E.cotangentComplex.comp l = LinearMap.id := by
    apply b.ext
    intro k
    change E.cotangentComplex (l (b k)) = b k
    rw [hl, hξd]
  have hld (z : E.Cotangent) : l (E.cotangentComplex z) = z := by
    apply hd.1
    exact LinearMap.congr_fun hdl (E.cotangentComplex z)
  refine ⟨fun k ↦ (ξ k).1, fun k ↦ ?_, fun k j ↦ ?_, fun a ↦ ?_⟩
  · rw [P.span_range_relation_eq_ker]
    exact (ξ k).2
  · have he := congrArg (fun z ↦ b.repr z j) (hξd k)
    rw [hcoord] at he
    simp only [Module.Basis.repr_self, Finsupp.single_apply] at he
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker]
    rw [map_sub, sub_eq_zero]
    simpa only [apply_ite, map_one, map_zero] using he
  · let z : E.ker := ⟨P.relation a, P.relation_mem_ker a⟩
    have he := congrArg l (b.sum_repr (E.cotangentComplex
      (Algebra.Extension.Cotangent.mk z)))
    rw [hld] at he
    simp only [map_sum, map_smul, hl, hcoord] at he
    have he' := (cotangent_mk_sum_mul P (fun k ↦ MvPolynomial.pderiv k (P.relation a)) ξ).trans he
    rw [P.span_range_relation_eq_ker]
    exact (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem _ _).mp he'

/-- Polynomial representatives of the two inverse identities make the
canonical conormal map bijective, hence the presented algebra formally étale.
No freeness or independence of the displayed relations is assumed. -/
theorem formallyEtale_of_polynomialInverse [Algebra R S]
    (P : Algebra.Presentation R S ι σ) {ξ : ι → MvPolynomial ι R}
    (hξ : PolynomialInverse P.relation ξ) : Algebra.FormallyEtale R S := by
  classical
  let E := P.toExtension
  let b := P.cotangentSpaceBasis
  letI : Algebra P.Ring S := P.algebra
  have hcoord (z : E.ker) (j : ι) :
      b.repr (E.cotangentComplex (Algebra.Extension.Cotangent.mk z)) j =
        MvPolynomial.aeval P.val (MvPolynomial.pderiv j z.1) :=
    P.toGenerators.cotangentSpaceBasis_repr_one_tmul z.1 j
  haveI : Algebra.FormallySmooth R E.Ring := by
    change Algebra.FormallySmooth R (MvPolynomial ι R)
    infer_instance
  let x : ι → E.ker := fun k ↦ ⟨ξ k, by
    change ξ k ∈ P.ker
    rw [← P.span_range_relation_eq_ker]
    exact hξ.1 k⟩
  let l : E.CotangentSpace →ₗ[S] E.Cotangent :=
    b.constr S (fun k ↦ Algebra.Extension.Cotangent.mk (x k))
  have hl k : l (b k) = Algebra.Extension.Cotangent.mk (x k) := b.constr_basis _ _ _
  have hdx k : E.cotangentComplex (Algebra.Extension.Cotangent.mk (x k)) = b k := by
    apply b.repr.injective
    ext j
    rw [hcoord]
    simp only [Module.Basis.repr_self, Finsupp.single_apply]
    have he := hξ.2.1 k j
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker,
      map_sub, sub_eq_zero] at he
    simpa only [x, apply_ite, map_one, map_zero] using he
  have hdl : E.cotangentComplex.comp l = LinearMap.id := by
    apply b.ext
    intro k
    change E.cotangentComplex (l (b k)) = b k
    rw [hl, hdx]
  have hld : l.comp E.cotangentComplex = LinearMap.id := by
    apply LinearMap.ext_on_range
      (Algebra.Extension.Cotangent.span_eq_top_of_span_eq_ker P.relation
        P.span_range_relation_eq_ker)
    intro a
    let z : E.ker := ⟨P.relation a, P.relation_mem_ker a⟩
    change l (E.cotangentComplex (Algebra.Extension.Cotangent.mk z)) =
      Algebra.Extension.Cotangent.mk z
    have he := congrArg l (b.sum_repr (E.cotangentComplex
      (Algebra.Extension.Cotangent.mk z)))
    simp only [map_sum, map_smul, hl, hcoord] at he
    rw [← he, ← cotangent_mk_sum_mul P (fun k ↦ MvPolynomial.pderiv k (P.relation a)) x]
    apply (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem _ _).mpr
    simpa only [x, ← P.span_range_relation_eq_ker] using hξ.2.2 a
  have hinj : Function.Injective E.cotangentComplex :=
    (show Function.LeftInverse l E.cotangentComplex from LinearMap.congr_fun hld).injective
  have hsurj : Function.Surjective E.cotangentComplex :=
    (show Function.RightInverse l E.cotangentComplex from LinearMap.congr_fun hdl).surjective
  refine ⟨?_, E.cotangentComplex_injective_iff.mp hinj⟩
  have hzero : E.toKaehler = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := hsurj y
    exact (E.exact_cotangentComplex_toKaehler _).mpr ⟨z, rfl⟩
  refine ⟨fun y z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := E.toKaehler_surjective y
  obtain ⟨z, rfl⟩ := E.toKaehler_surjective z
  simp only [hzero, LinearMap.zero_apply]

end Polynomial

end KaehlerDifferential.Conormal
