module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Extension.Presentation.Core
public import ReasLib.RingTheory.Kaehler.Conormal

/-!
# Finite coefficients in preserved filtered colimits of algebras

These lemmas use the specified cocone and its underlying colimit of types.
The object and morphism universes of the indexing category are independent;
no bound on either universe is imposed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Limits
open scoped TensorProduct

universe u uJ vJ

namespace CommAlgCat.FilteredColimit.FinitePresentation

variable {A : Type u} [CommRing A]
variable {J : Type vJ} [Category.{uJ} J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} A) (c : Cocone F)
variable [PreservesColimit F (forget (CommAlgCat.{u} A))]

/-- A finite family of coefficients has representatives at one common stage.
The empty family is included, since a filtered category is nonempty. -/
theorem exists_coefficients (hc : IsColimit c) {α : Type*} [Finite α] (x : α → c.pt) :
    ∃ (j : J) (y : α → F.obj j), ∀ a, c.ι.app j (y a) = x a := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  have hc' := isColimitOfPreserves (forget (CommAlgCat.{u} A)) hc
  choose j y hy using fun a ↦ Types.jointly_surjective_of_isColimit hc' (x a)
  obtain ⟨i, hi⟩ : ∃ i, ∀ a, Nonempty (j a ⟶ i) := by
    simpa using! IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f : ∀ a, j a ⟶ i := fun a ↦ Classical.choice (hi a)
  refine ⟨i, fun a ↦ F.map (f a) (y a), fun a ↦ ?_⟩
  exact (congrArg (fun g : F.obj (j a) ⟶ c.pt ↦ g (y a)) (c.w (f a))).trans (hy a)

/-- Finitely many equalities of coefficients from a fixed stage hold after
one common transition. -/
theorem exists_coefficient_equalities (hc : IsColimit c) {α : Type*} [Finite α] {i : J}
    (x y : α → F.obj i) (h : ∀ a, c.ι.app i (x a) = c.ι.app i (y a)) :
    ∃ (j : J) (f : i ⟶ j), ∀ a, F.map f (x a) = F.map f (y a) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  have hc' := isColimitOfPreserves (forget (CommAlgCat.{u} A)) hc
  choose j f hf using fun a ↦
    (Types.FilteredColimit.isColimit_eq_iff' hc' (x a) (y a)).mp (h a)
  obtain ⟨d⟩ := IsFiltered.cocone_nonempty (WidePushoutShape.wideSpan i j f)
  refine ⟨d.pt, d.ι.app none, fun a ↦ ?_⟩
  have hd : f a ≫ d.ι.app (some a) = d.ι.app none := d.w (.init a)
  rw [← hd, F.map_comp]
  change F.map (d.ι.app (some a)) (F.map (f a) (x a)) =
    F.map (d.ι.app (some a)) (F.map (f a) (y a))
  exact congrArg (F.map (d.ι.app (some a))) (hf a)

/-- A finite family of polynomial relations is obtained by mapping a family
of polynomials from one common stage. The construction is the finite sum
of monomials with the lifted coefficients. -/
theorem exists_relations (hc : IsColimit c) {ι α : Type*} [Finite α]
    (p : α → MvPolynomial ι c.pt) :
    ∃ (j : J) (q : α → MvPolynomial ι (F.obj j)),
      ∀ a, MvPolynomial.map (c.ι.app j).hom.toRingHom (q a) = p a := by
  classical
  obtain ⟨j, r, hr⟩ := exists_coefficients F c hc
    (fun a : Σ a, ↥(p a).support ↦ MvPolynomial.coeff a.2.1 (p a.1))
  refine ⟨j, fun a ↦ ∑ d ∈ (p a).support.attach,
    MvPolynomial.monomial d.1 (r ⟨a, d⟩), fun a ↦ ?_⟩
  have hr' (b : Σ a, ↥(p a).support) :
      (c.ι.app j).hom.toRingHom (r b) = MvPolynomial.coeff b.2.1 (p b.1) := hr b
  simp only [map_sum, MvPolynomial.map_monomial, hr']
  exact (Finset.sum_attach (p a).support
    (fun d ↦ MvPolynomial.monomial d (MvPolynomial.coeff d (p a)))).trans
      (MvPolynomial.support_sum_monomial_coeff (p a))

/-- Finitely many polynomial identities at a stage that hold in the colimit
hold after one common transition. Only the coefficients in the finite union
of the supports have to be checked. -/
theorem exists_relation_equalities (hc : IsColimit c) {ι α : Type*} [Finite α] {i : J}
    (p q : α → MvPolynomial ι (F.obj i))
    (h : ∀ a, MvPolynomial.map (c.ι.app i).hom.toRingHom (p a) =
      MvPolynomial.map (c.ι.app i).hom.toRingHom (q a)) :
    ∃ (j : J) (f : i ⟶ j), ∀ a,
      MvPolynomial.map (F.map f).hom.toRingHom (p a) =
        MvPolynomial.map (F.map f).hom.toRingHom (q a) := by
  classical
  let s a := (p a).support ∪ (q a).support
  obtain ⟨j, f, hf⟩ := exists_coefficient_equalities F c hc
    (fun a : Σ a, ↥(s a) ↦ MvPolynomial.coeff a.2.1 (p a.1))
    (fun a : Σ a, ↥(s a) ↦ MvPolynomial.coeff a.2.1 (q a.1)) (by
      intro a
      change (c.ι.app i).hom.toRingHom (MvPolynomial.coeff a.2.1 (p a.1)) =
        (c.ι.app i).hom.toRingHom (MvPolynomial.coeff a.2.1 (q a.1))
      simpa only [MvPolynomial.coeff_map] using
        congrArg (MvPolynomial.coeff a.2.1) (h a.1))
  refine ⟨j, f, fun a ↦ ?_⟩
  ext d
  simp only [MvPolynomial.coeff_map]
  by_cases hd : d ∈ s a
  · exact hf ⟨a, ⟨d, hd⟩⟩
  · have hp : MvPolynomial.coeff d (p a) = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hp ↦ hd (Finset.mem_union_left _ hp)
    have hq : MvPolynomial.coeff d (q a) = 0 :=
      MvPolynomial.notMem_support_iff.mp fun hq ↦ hd (Finset.mem_union_right _ hq)
    simp [hp, hq]

omit [IsFiltered J] [PreservesColimit F (forget (CommAlgCat.{u} A))] in
/-- Polynomial base change along a transition followed by a specified cocone
leg is polynomial base change along the original leg. -/
theorem map_relation_transition {ι : Type*} {i j : J} (f : i ⟶ j)
    (p : MvPolynomial ι (F.obj i)) :
    MvPolynomial.map (c.ι.app j).hom.toRingHom
        (MvPolynomial.map (F.map f).hom.toRingHom p) =
      MvPolynomial.map (c.ι.app i).hom.toRingHom p := by
  ext d
  simp only [MvPolynomial.coeff_map]
  exact congrArg (fun g : F.obj i ⟶ c.pt ↦ g (MvPolynomial.coeff d p)) (c.w f)

omit [IsFiltered J] [PreservesColimit F (forget (CommAlgCat.{u} A))] in
/-- Polynomial base change respects composition of diagram transitions. -/
theorem map_relation_comp {ι : Type*} {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (p : MvPolynomial ι (F.obj i)) :
    MvPolynomial.map (F.map g).hom.toRingHom
        (MvPolynomial.map (F.map f).hom.toRingHom p) =
      MvPolynomial.map (F.map (f ≫ g)).hom.toRingHom p := by
  ext d
  simp only [MvPolynomial.coeff_map]
  exact congrArg (fun h : F.obj i ⟶ F.obj k ↦ h (MvPolynomial.coeff d p))
    (F.map_comp f g).symm

/-- Membership in a finitely generated polynomial ideal, for finitely many
polynomials from a fixed stage, is witnessed after one common transition.
The proof lifts actual finite linear-combination witnesses and then descends
the resulting polynomial identities. -/
theorem eventually_mem_span (hc : IsColimit c) {ι α β : Type*} [Finite α] [Finite β]
    {i : J} (q : α → MvPolynomial ι (F.obj i)) (p : β → MvPolynomial ι (F.obj i))
    (hp : ∀ b, MvPolynomial.map (c.ι.app i).hom.toRingHom (p b) ∈
      Ideal.span (Set.range fun a ↦ MvPolynomial.map (c.ι.app i).hom.toRingHom (q a))) :
    ∃ (j : J) (f : i ⟶ j), ∀ b,
      MvPolynomial.map (F.map f).hom.toRingHom (p b) ∈
        Ideal.span (Set.range fun a ↦ MvPolynomial.map (F.map f).hom.toRingHom (q a)) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype β := Fintype.ofFinite β
  choose r hr using fun b ↦ Ideal.mem_span_range_iff_exists_fun.mp (hp b)
  obtain ⟨j, s, hs⟩ := exists_relations F c hc (fun ba : β × α ↦ r ba.1 ba.2)
  let k := IsFiltered.max i j
  let f : i ⟶ k := IsFiltered.leftToMax i j
  let g : j ⟶ k := IsFiltered.rightToMax i j
  let q' a := MvPolynomial.map (F.map f).hom.toRingHom (q a)
  let s' b a := MvPolynomial.map (F.map g).hom.toRingHom (s (b, a))
  have he b :
      MvPolynomial.map (c.ι.app k).hom.toRingHom (∑ a, s' b a * q' a) =
        MvPolynomial.map (c.ι.app k).hom.toRingHom
          (MvPolynomial.map (F.map f).hom.toRingHom (p b)) := by
    simp only [map_sum, map_mul, q', s', map_relation_transition F c, hs]
    exact hr b
  obtain ⟨l, h, hh⟩ := exists_relation_equalities F c hc
    (fun b ↦ ∑ a, s' b a * q' a)
    (fun b ↦ MvPolynomial.map (F.map f).hom.toRingHom (p b)) he
  refine ⟨l, f ≫ h, fun b ↦ Ideal.mem_span_range_iff_exists_fun.mpr ?_⟩
  refine ⟨fun a ↦ MvPolynomial.map (F.map h).hom.toRingHom (s' b a), ?_⟩
  simpa only [map_sum, map_mul, q', map_relation_comp F] using hh b

private theorem span_range_sq {S α : Type*} [CommRing S] (q : α → S) :
    Ideal.span (Set.range q) ^ 2 =
      Ideal.span (Set.range fun a : α × α ↦ q a.1 * q a.2) := by
  rw [pow_two, Ideal.span_mul_span]
  congr 1
  ext z
  simp only [Set.mem_mul, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact ⟨(a, b), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩

/-- Finitely many polynomial identities modulo the square of a displayed
finitely generated ideal descend to one stage. This is the form needed for
the two inverse identities of the conormal map in tag `07RI`. -/
theorem eventually_mem_span_sq (hc : IsColimit c) {ι α β : Type*} [Finite α] [Finite β]
    {i : J} (q : α → MvPolynomial ι (F.obj i)) (p : β → MvPolynomial ι (F.obj i))
    (hp : ∀ b, MvPolynomial.map (c.ι.app i).hom.toRingHom (p b) ∈
      Ideal.span (Set.range fun a ↦ MvPolynomial.map (c.ι.app i).hom.toRingHom (q a)) ^ 2) :
    ∃ (j : J) (f : i ⟶ j), ∀ b,
      MvPolynomial.map (F.map f).hom.toRingHom (p b) ∈
        Ideal.span (Set.range fun a ↦ MvPolynomial.map (F.map f).hom.toRingHom (q a)) ^ 2 := by
  have h := eventually_mem_span F c hc (fun a : α × α ↦ q a.1 * q a.2) p (by
    intro b
    rw [span_range_sq] at hp
    simpa only [map_mul] using hp b)
  obtain ⟨j, f, hf⟩ := h
  refine ⟨j, f, fun b ↦ ?_⟩
  rw [span_range_sq]
  simpa only [map_mul] using hf b

/-- The two inverse identities of a fixed polynomial conormal map descend
together. The stage relations are exactly the images of the given relations;
the only lifted coefficients are those of the inverse representatives. -/
theorem exists_polynomialInverse (hc : IsColimit c) {ι σ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite σ] {i : J}
    (q : σ → MvPolynomial ι (F.obj i)) (ξ : ι → MvPolynomial ι c.pt)
    (hξ : KaehlerDifferential.Conormal.PolynomialInverse
      (fun a ↦ MvPolynomial.map (c.ι.app i).hom.toRingHom (q a)) ξ) :
    ∃ (j : J) (f : i ⟶ j) (ξj : ι → MvPolynomial ι (F.obj j)),
      KaehlerDifferential.Conormal.PolynomialInverse
        (fun a ↦ MvPolynomial.map (F.map f).hom.toRingHom (q a)) ξj := by
  classical
  let ρ (j : J) : F.obj j →+* c.pt := (c.ι.app j).hom.toRingHom
  change KaehlerDifferential.Conormal.PolynomialInverse
    (fun a ↦ MvPolynomial.map (ρ i) (q a)) ξ at hξ
  obtain ⟨i₁, ξ₁, hξ₁⟩ := exists_relations F c hc ξ
  let k := IsFiltered.max i i₁
  let f : i ⟶ k := IsFiltered.leftToMax i i₁
  let g : i₁ ⟶ k := IsFiltered.rightToMax i i₁
  let qk a := MvPolynomial.map (F.map f).hom.toRingHom (q a)
  let ξk a := MvPolynomial.map (F.map g).hom.toRingHom (ξ₁ a)
  have hqk a : MvPolynomial.map (ρ k) (qk a) =
      MvPolynomial.map (ρ i) (q a) :=
    map_relation_transition F c f _
  have hxk a : MvPolynomial.map (ρ k) (ξk a) = ξ a :=
    (map_relation_transition F c g _).trans (hξ₁ a)
  let errors : ι ⊕ (ι × ι) → MvPolynomial ι (F.obj k) :=
    Sum.elim ξk (fun kl ↦ MvPolynomial.pderiv kl.2 (ξk kl.1) -
      (if kl.1 = kl.2 then 1 else 0))
  obtain ⟨l, t, ht⟩ := eventually_mem_span F c hc qk errors (by
    intro b
    change MvPolynomial.map (ρ k) (errors b) ∈
      Ideal.span (Set.range fun a ↦ MvPolynomial.map (ρ k) (qk a))
    cases b with
    | inl a =>
      simpa only [errors, Sum.elim_inl, hxk, hqk] using hξ.1 a
    | inr kl =>
      simpa only [errors, Sum.elim_inr, map_sub, apply_ite, map_one, map_zero,
        ← MvPolynomial.pderiv_map, hxk, hqk] using hξ.2.1 kl.1 kl.2)
  let ql a := MvPolynomial.map (F.map t).hom.toRingHom (qk a)
  let ξl a := MvPolynomial.map (F.map t).hom.toRingHom (ξk a)
  have hxl a : ξl a ∈ Ideal.span (Set.range ql) := ht (.inl a)
  have hrl a b : MvPolynomial.pderiv b (ξl a) - (if a = b then 1 else 0) ∈
      Ideal.span (Set.range ql) := by
    simpa only [errors, Sum.elim_inr, map_sub, apply_ite, map_one, map_zero,
      ← MvPolynomial.pderiv_map] using ht (.inr (a, b))
  have hql a : MvPolynomial.map (ρ l) (ql a) =
      MvPolynomial.map (ρ i) (q a) :=
    (map_relation_transition F c t _).trans (hqk a)
  have hxxl a : MvPolynomial.map (ρ l) (ξl a) = ξ a :=
    (map_relation_transition F c t _).trans (hxk a)
  let leftErrors a := (∑ b, MvPolynomial.pderiv b (ql a) * ξl b) - ql a
  obtain ⟨m, s, hs⟩ := eventually_mem_span_sq F c hc ql leftErrors (by
    intro a
    change MvPolynomial.map (ρ l) (leftErrors a) ∈
      Ideal.span (Set.range fun a ↦ MvPolynomial.map (ρ l) (ql a)) ^ 2
    simpa only [leftErrors, map_sub, map_sum, map_mul,
      ← MvPolynomial.pderiv_map, hql, hxxl] using hξ.2.2 a)
  let qm a := MvPolynomial.map (F.map s).hom.toRingHom (ql a)
  let ξm a := MvPolynomial.map (F.map s).hom.toRingHom (ξl a)
  have hI : Ideal.map (MvPolynomial.map (F.map s).hom.toRingHom)
      (Ideal.span (Set.range ql)) = Ideal.span (Set.range qm) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hm : KaehlerDifferential.Conormal.PolynomialInverse qm ξm := by
    refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
    · simpa only [hI] using
        Ideal.mem_map_of_mem (MvPolynomial.map (F.map s).hom.toRingHom) (hxl a)
    · have h := Ideal.mem_map_of_mem
        (MvPolynomial.map (F.map s).hom.toRingHom) (hrl a b)
      simpa only [hI, map_sub, apply_ite, map_one, map_zero,
        ← MvPolynomial.pderiv_map] using h
    · simpa only [leftErrors, qm, ξm, map_sub, map_sum, map_mul,
        ← MvPolynomial.pderiv_map] using hs a
  refine ⟨m, f ≫ t ≫ s, ξm, ?_⟩
  simpa only [qm, ql, qk, map_relation_comp F, Category.assoc] using hm

/-- A finitely presented algebra has an actual polynomial-quotient model at
one stage. The scalar structure in the tensor product is exactly the given
cocone leg. The model and both comparison maps are the constructions in
`Algebra.Presentation.ModelOfHasCoeffs` and
`Algebra.Presentation.tensorModelOfHasCoeffsEquiv`, applied to the coefficient
representatives supplied by `exists_coefficients`. -/
theorem exists_model (hc : IsColimit c) (B : Type*) [CommRing B] [Algebra c.pt B]
    [Algebra.FinitePresentation c.pt B] :
    ∃ (j : J) (B_j : Type u) (_ : CommRing B_j) (_ : Algebra (F.obj j) B_j),
      letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toRingHom.toAlgebra
      Algebra.FinitePresentation (F.obj j) B_j ∧
        Nonempty (B ≃ₐ[c.pt] c.pt ⊗[F.obj j] B_j) := by
  classical
  let P := Algebra.Presentation.ofFinitePresentation c.pt B
  letI : Fintype P.coeffs := P.finite_coeffs.fintype
  obtain ⟨j, y, hy⟩ := exists_coefficients F c hc (fun x : P.coeffs ↦ (x : c.pt))
  letI : Algebra (F.obj j) c.pt := (c.ι.app j).hom.toRingHom.toAlgebra
  letI : Algebra (F.obj j) B :=
    ((algebraMap c.pt B).comp (c.ι.app j).hom.toRingHom).toAlgebra
  letI : IsScalarTower (F.obj j) c.pt B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : P.HasCoeffs (F.obj j) :=
    ⟨fun x hx ↦ ⟨y ⟨x, hx⟩, hy ⟨x, hx⟩⟩⟩
  exact ⟨j, P.ModelOfHasCoeffs (F.obj j), inferInstance, inferInstance,
    inferInstance, ⟨(P.tensorModelOfHasCoeffsEquiv (F.obj j)).symm⟩⟩

end CommAlgCat.FilteredColimit.FinitePresentation

namespace Algebra.Presentation

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Base change of a fixed polynomial presentation, with exactly the images
of its displayed relations. This applies at every stage and at the colimit;
no new presentation or coefficient representatives are selected. Finiteness
of the generators and relations is unnecessary for this comparison. -/
noncomputable def polynomialQuotientBaseChangeEquiv
    (P : Presentation R S ι σ) (T : Type*) [CommRing T] [Algebra R T] :
    (MvPolynomial ι T ⧸ Ideal.span
      (Set.range fun r ↦ MvPolynomial.map (algebraMap R T) (P.relation r))) ≃ₐ[T]
      T ⊗[R] S :=
  (Ideal.quotientEquivAlgOfEq T (P.baseChange T).span_range_relation_eq_ker).trans
    ((P.baseChange T).quotientEquiv.restrictScalars T)

/-- The fixed-presentation comparison is evaluation at the base-changed
original generators. -/
@[simp]
theorem polynomialQuotientBaseChangeEquiv_mk
    (P : Presentation R S ι σ) (T : Type*) [CommRing T] [Algebra R T]
    (p : MvPolynomial ι T) :
    P.polynomialQuotientBaseChangeEquiv T (Ideal.Quotient.mk _ p) =
      MvPolynomial.aeval (fun i ↦ (1 : T) ⊗ₜ[R] P.val i) p := by
  change (P.baseChange T).quotientEquiv (Ideal.Quotient.mk _ p) = _
  rw [Algebra.Presentation.quotientEquiv_mk, Algebra.Generators.algebraMap_apply]
  rfl

section TensorBaseChange

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

/-- The polynomial-quotient description of the specified base change
`C ⊗[A] T` of a fixed presentation of `C` over `B`. Its coefficient ring is
exactly `B ⊗[A] T`, and its relations are the images of the original relations.
Taking `T = F.obj j` or `T = c.pt` gives the two comparisons in tag `07RI`. -/
noncomputable def tensorPolynomialQuotientEquiv
    (P : Presentation B C ι σ) (T : Type*) [CommRing T] [Algebra A T] :
    (MvPolynomial ι (B ⊗[A] T) ⧸ Ideal.span
      (Set.range fun r ↦ MvPolynomial.map (algebraMap B (B ⊗[A] T)) (P.relation r))) ≃ₐ[A]
      C ⊗[A] T :=
  ((P.polynomialQuotientBaseChangeEquiv (B ⊗[A] T)).restrictScalars A).trans
    (((Algebra.TensorProduct.comm B (B ⊗[A] T) C).restrictScalars A).trans
      ((Algebra.TensorProduct.cancelBaseChange A B B C T).restrictScalars A))

/-- The displayed polynomial variable goes to the original generator in the
specified base-changed algebra. -/
@[simp]
theorem tensorPolynomialQuotientEquiv_X
    (P : Presentation B C ι σ) (T : Type*) [CommRing T] [Algebra A T] (i : ι) :
    P.tensorPolynomialQuotientEquiv T (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      P.val i ⊗ₜ[A] (1 : T) := by
  simp [tensorPolynomialQuotientEquiv, polynomialQuotientBaseChangeEquiv_mk,
    Algebra.TensorProduct.one_def]

/-- On coefficients the comparison is the original algebra map tensored
with the identity, as required for the fixed morphism in tag `07RI`. -/
@[simp]
theorem tensorPolynomialQuotientEquiv_C_tmul
    (P : Presentation B C ι σ) (T : Type*) [CommRing T] [Algebra A T] (b : B) (t : T) :
    P.tensorPolynomialQuotientEquiv T
      (Ideal.Quotient.mk _ (MvPolynomial.C (b ⊗ₜ[A] t))) =
        algebraMap B C b ⊗ₜ[A] t := by
  simp [tensorPolynomialQuotientEquiv, polynomialQuotientBaseChangeEquiv_mk,
    Algebra.smul_def]

/-- The same canonical comparison over the whole tensor coefficient ring.
The scalar action on the target is the specified tensor product map. -/
noncomputable def tensorPolynomialQuotientEquivOver
    (P : Presentation B C ι σ) (T : Type*) [CommRing T] [Algebra A T] :
    letI : Algebra (B ⊗[A] T) (C ⊗[A] T) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
        (AlgHom.id A T)).toRingHom.toAlgebra
    (MvPolynomial ι (B ⊗[A] T) ⧸ Ideal.span
      (Set.range fun r ↦ MvPolynomial.map (algebraMap B (B ⊗[A] T)) (P.relation r))) ≃ₐ[B ⊗[A] T]
      C ⊗[A] T := by
  letI : Algebra (B ⊗[A] T) (C ⊗[A] T) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
      (AlgHom.id A T)).toRingHom.toAlgebra
  refine { (P.tensorPolynomialQuotientEquiv T).toRingEquiv with commutes' := ?_ }
  intro z
  change P.tensorPolynomialQuotientEquiv T (algebraMap _ _ z) = algebraMap _ _ z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b t => exact P.tensorPolynomialQuotientEquiv_C_tmul T b t
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Changing the scalar packaging of the fixed-presentation comparison does
not change its underlying map. -/
theorem tensorPolynomialQuotientEquivOver_apply
    (P : Presentation B C ι σ) (T : Type*) [CommRing T] [Algebra A T]
    (z : MvPolynomial ι (B ⊗[A] T) ⧸ Ideal.span
      (Set.range fun r ↦ MvPolynomial.map (algebraMap B (B ⊗[A] T)) (P.relation r))) :
    P.tensorPolynomialQuotientEquivOver T z = P.tensorPolynomialQuotientEquiv T z := rfl

end TensorBaseChange

end Algebra.Presentation
