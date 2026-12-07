module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.Etale.FilteredColimit
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import ReasLib.Algebra.Category.CommAlgCat.IndEtale.Presentation
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale

@[expose] public section

/-!
# Composition for ind-etale ring maps

This leaf owns both ordinary composition and the comparison map between two
ind-etale algebras over a common base.
-/

universe u v w uA uB

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open scoped TensorProduct

namespace CommRingCat

instance etale_isStableUnderComposition :
    etale.{u}.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

instance etale_isStableUnderCobaseChange :
    etale.{u}.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual étale stage model gives the required pushout square. -/
instance etale_preIndSpreads : PreIndSpreads.{u} etale.{u} where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    letI : Algebra c.pt T := f.hom.toAlgebra
    letI : Algebra.Etale c.pt T := hf
    obtain ⟨j, B, _, _, hB, ⟨e⟩⟩ :=
      FilteredColimit.Etale.exists_stage D c hc T
    letI : Algebra (D.obj j) c.pt := FilteredColimit.stageAlgebra D c j
    let f' : D.obj j ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap (D.obj j) B)
    let g : CommRingCat.of B ⟶ T := CommRingCat.ofHom
      (e.symm.toRingEquiv.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
    refine ⟨j, CommRingCat.of B, f', g, ?_, RingHom.etale_algebraMap.mpr hB⟩
    apply (CommRingCat.isPushout_tensorProduct (D.obj j) c.pt B).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm.toRingEquiv.toCommRingCatIso
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      rfl
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      rfl
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact e.symm.commutes a
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite-presentation map into a composite ind-étale target factors
through an actual étale algebra. The two supplied filtered diagrams and
the descended étale pushout square determine the factorization. -/
theorem etale_ind_comp_factorization
    {X Y Z : CommRingCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ind.{u} etale f) (hg : ind.{u} etale g)
    {T : CommRingCat.{u}} (p : X ⟶ T) (a : T ⟶ Z)
    (hp : p.hom.FinitePresentation) (ha : p ≫ a = f ≫ g) :
    ∃ (W : CommRingCat.{u}) (b : T ⟶ W) (c : W ⟶ Z),
      b ≫ c = a ∧ etale (p ≫ b) := by
  obtain ⟨J₁, _, _, D₁, s₁, t₁, ht₁, h₁⟩ := hf
  obtain ⟨J₂, _, _, D₂, s₂, t₂, ht₂, h₂⟩ := hg
  letI : IsFinitelyPresentable (CategoryTheory.Under.mk p) :=
    CommRingCat.isFinitelyPresentable_hom p hp
  obtain ⟨j₂, q, hcomp, hq⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under
    ht₂ p ((Functor.const _).map f ≫ s₂) a (by simp [h₂, ha])
  obtain ⟨j₁, W, f', g', hsquare, hf'⟩ :=
    etale.exists_isPushout_of_isFiltered ht₁ (s₂.app j₂) (h₂ j₂).left
  let D' : Under j₁ ⥤ CommRingCat.{u} :=
    (Under.post D₁ ⋙ Under.pushout f') ⋙ CategoryTheory.Under.forget _
  let c' : Cocone D' :=
    (Under.pushout f' ⋙ CategoryTheory.Under.forget _).mapCocone
      ((Cocone.mk _ t₁).underPost j₁) |>.extend hsquare.isoPushout.inv
  let hc' : IsColimit c' :=
    IsColimit.extendIso _ (isColimitOfPreserves _ (ht₁.underPost j₁))
  let s' : (Functor.const (Under j₁)).obj X ⟶ D' :=
    { app k := s₁.app k.right ≫ pushout.inl _ _
      naturality k l b := by
        have h := s₁.naturality b.right
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h
        simp [h, D'] }
  obtain ⟨j₃, b, hcomp', hb⟩ := IsFinitelyPresentable.exists_hom_of_isColimit_under
    hc' p s' q (by
      intro k
      simp [c', s', hcomp, reassoc_of% (h₁ k.right).right])
  refine ⟨D'.obj j₃, b, c'.ι.app j₃ ≫ t₂.app j₂, ?_, ?_⟩
  · rwa [reassoc_of% hb]
  · rw [hcomp']
    exact etale.comp_mem _ _ (h₁ _).left (etale.pushout_inl _ _ hf')

end CommRingCat

namespace CommAlgCat.IndEtale

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite square presentation represents an étale algebra in the existing
small factorization index, with its specified map to the target. -/
private theorem exists_factorization_equiv
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    {S : Type v} [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (f : S →ₐ[R] T) :
    ∃ (P : Factorization R T) (e : S ≃ₐ[R] P.Ring),
      P.toTarget.comp e.toAlgHom = f := by
  classical
  obtain ⟨n, P⟩ := squarePresentation R S
  let e := P.toPresentation.relationQuotientEquiv
  let perm : Equiv.Perm (Fin n) :=
    Equiv.ofBijective P.map ⟨P.map_inj, Finite.surjective_of_injective P.map_inj⟩
  have hm : P.jacobiMatrix = (jacobiMatrix n P.relation).submatrix perm id := by
    apply Matrix.ext
    intro i j
    exact P.jacobiMatrix_apply i j
  have hu : IsUnit (algebraMap P.Ring S (jacobiMatrix n P.relation).det) := by
    have h := P.jacobian_isUnit
    rw [P.jacobian_eq_jacobiMatrix_det, hm, Matrix.det_permute, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hunit : IsUnit (presentationJacobian n P.relation) := by
    have h := hu.map e.symm.toRingEquiv.toRingHom
    change IsUnit (e.symm (algebraMap P.Ring S (jacobiMatrix n P.relation).det)) at h
    rw [P.algebraMap_eq] at h
    change IsUnit (e.symm (MvPolynomial.aeval P.val (jacobiMatrix n P.relation).det)) at h
    rw [← Algebra.Presentation.relationQuotientEquiv_mk
      P.toPresentation, AlgEquiv.symm_apply_apply] at h
    exact h
  let Q : Factorization R T :=
    Factorization.ofRelations n P.relation hunit (f.comp e.toAlgHom)
  refine ⟨Q, e.symm, ?_⟩
  ext a
  exact congrArg f (e.apply_symm_apply a)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The existing small index is filtered because every étale algebra over
the target is represented in it, and pointed tensor products and difference
quotients give common stages. -/
private theorem factorization_filtered
    (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] :
    IsFiltered (FactorizationIndex R T) := by
  let F : FactorizationIndex R T ⥤ CommAlgCat.Over.Etale.category R T :=
    { obj := fun P =>
        { obj := Factorization.toOver P
          property := RingHom.etale_algebraMap.mpr P.etale }
      map := fun f => ObjectProperty.homMk f.hom }
  let hF : F.FullyFaithful :=
    { preimage := fun f => InducedCategory.homMk f.hom }
  letI : F.Full := hF.full
  letI : F.Faithful := hF.faithful
  apply IsFiltered.of_exists_of_isFiltered_of_fullyFaithful F
  intro A
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  obtain ⟨P, e, he⟩ := exists_factorization_equiv A.obj.hom.hom
  refine ⟨P, ⟨ObjectProperty.homMk
    (Over.homMk (CommAlgCat.ofHom e.toAlgHom) ?_)⟩⟩
  exact congrArg CommAlgCat.ofHom he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The finite-presentation factorization criterion, implemented using the
existing small index of square étale presentations. -/
private theorem ind_of_etale_factorizations
    {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
    (hfac : ∀ (S : CommAlgCat.{u} R) [Algebra.FinitePresentation R S]
      (a : S →ₐ[R] T), ∃ (W : CommAlgCat.{u} R) (b : S →ₐ[R] W) (c : W →ₐ[R] T),
        c.comp b = a ∧ Algebra.Etale R W) :
    ind.{u} CommRingCat.etale (CommRingCat.ofHom (algebraMap R T)) := by
  classical
  let K := FactorizationIndex R T
  letI : IsFiltered K := factorization_filtered R T
  let F := diagram R T ⋙ forget₂ (CommAlgCat R) CommRingCat
  let c := (forget₂ (CommAlgCat R) CommRingCat).mapCocone (toTargetCocone R T)
  have factor (S : CommAlgCat.{u} R) [Algebra.FinitePresentation R S]
      (a : S →ₐ[R] T) :
      ∃ (P : K) (b : S →ₐ[R] P.Ring), P.toTarget.comp b = a := by
    obtain ⟨W, b, d, hbd, hW⟩ := hfac S a
    letI : Algebra.Etale R W := hW
    obtain ⟨P, e, he⟩ := exists_factorization_equiv d
    refine ⟨P, e.toAlgHom.comp b, ?_⟩
    rw [← AlgHom.comp_assoc, he, hbd]
  have cover (z : T) : ∃ (P : K) (a : P.Ring), P.toTarget a = z := by
    let a : MvPolynomial Unit R →ₐ[R] T := MvPolynomial.aeval (fun _ => z)
    obtain ⟨P, b, hb⟩ := factor (CommAlgCat.of R (MvPolynomial Unit R)) a
    refine ⟨P, b (MvPolynomial.X ()), ?_⟩
    simpa only [AlgHom.comp_apply, a, MvPolynomial.aeval_X] using
      AlgHom.congr_fun hb (MvPolynomial.X ())
  have relation {P Q : K} (a : P.Ring) (b : Q.Ring)
      (hab : P.toTarget a = Q.toTarget b) :
      ∃ (V : K) (f : P ⟶ V) (g : Q ⟶ V),
        (F.map f).hom a = (F.map g).hom b := by
    letI : Algebra.Etale R P.Ring := P.etale
    letI : Algebra.Etale R Q.Ring := Q.etale
    let B := P.Ring ⊗[R] Q.Ring
    letI : Algebra.Etale R B := Algebra.Etale.comp R P.Ring B
    let I : Ideal B := Ideal.span {a ⊗ₜ[R] (1 : Q.Ring) - (1 : P.Ring) ⊗ₜ[R] b}
    letI : Algebra.FinitePresentation R (B ⧸ I) :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_singleton _))
    let t₀ : B →ₐ[R] T := Algebra.TensorProduct.lift P.toTarget Q.toTarget
      (fun _ _ => Commute.all _ _)
    have hI : ∀ x, x ∈ I → t₀ x = 0 := by
      change I ≤ RingHom.ker t₀.toRingHom
      apply Ideal.span_le.mpr
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change t₀ (a ⊗ₜ[R] (1 : Q.Ring) - (1 : P.Ring) ⊗ₜ[R] b) = 0
      rw [map_sub]
      change P.toTarget a * Q.toTarget 1 - P.toTarget 1 * Q.toTarget b = 0
      rw [map_one, map_one, mul_one, one_mul, hab, sub_self]
    let t : B ⧸ I →ₐ[R] T := Ideal.Quotient.liftₐ I t₀ hI
    obtain ⟨V, k, hk⟩ := factor (CommAlgCat.of R (B ⧸ I)) t
    let l : P.Ring →ₐ[R] V.Ring :=
      k.comp ((Ideal.Quotient.mkₐ R I).comp Algebra.TensorProduct.includeLeft)
    let r : Q.Ring →ₐ[R] V.Ring :=
      k.comp ((Ideal.Quotient.mkₐ R I).comp Algebra.TensorProduct.includeRight)
    have hl : V.toTarget.comp l = P.toTarget := by
      ext x
      have h := AlgHom.congr_fun hk (Ideal.Quotient.mk I (x ⊗ₜ[R] (1 : Q.Ring)))
      change V.toTarget (l x) = P.toTarget x * Q.toTarget 1 at h
      rw [map_one, mul_one] at h
      exact h
    have hr : V.toTarget.comp r = Q.toTarget := by
      ext x
      have h := AlgHom.congr_fun hk (Ideal.Quotient.mk I ((1 : P.Ring) ⊗ₜ[R] x))
      change V.toTarget (r x) = P.toTarget 1 * Q.toTarget x at h
      rw [map_one, one_mul] at h
      exact h
    refine ⟨V, FactorizationHom.toIndexHom ⟨l, hl⟩,
      FactorizationHom.toIndexHom ⟨r, hr⟩, ?_⟩
    change k (Ideal.Quotient.mk I (a ⊗ₜ[R] (1 : Q.Ring))) =
      k (Ideal.Quotient.mk I ((1 : P.Ring) ⊗ₜ[R] b))
    apply congrArg k
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  let hc := colimit.isColimit F
  let comparison := hc.desc c
  have hcomp (P : K) (a : P.Ring) :
      comparison.hom ((colimit.ι F P).hom a) = P.toTarget a :=
    congrArg (fun f => f.hom a) (hc.fac c P)
  have htype := isColimitOfPreserves (forget CommRingCat) hc
  have hbij : Function.Bijective comparison := by
    constructor
    · intro x y hxy
      obtain ⟨P, a, rfl⟩ := Types.jointly_surjective_of_isColimit htype x
      obtain ⟨Q, b, rfl⟩ := Types.jointly_surjective_of_isColimit htype y
      change comparison.hom ((colimit.ι F P).hom a) =
        comparison.hom ((colimit.ι F Q).hom b) at hxy
      rw [hcomp, hcomp] at hxy
      change (colimit.ι F P).hom a = (colimit.ι F Q).hom b
      obtain ⟨V, f, g, he⟩ := relation a b hxy
      exact (Types.FilteredColimit.isColimit_eq_iff _ htype).mpr ⟨V, f, g, he⟩
    · intro z
      obtain ⟨P, a, ha⟩ := cover z
      exact ⟨(colimit.ι F P).hom a, (hcomp P a).trans ha⟩
  letI : IsIso comparison := (ConcreteCategory.isIso_iff_bijective comparison).mpr hbij
  have hc' : IsColimit c := hc.ofPointIso
  let fromBase : (Functor.const K).obj (CommRingCat.of R) ⟶ F :=
    { app := fun P => CommRingCat.ofHom (algebraMap R P.Ring)
      naturality := fun {P Q} f => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact ((FactorizationHom.ofIndexHom f).hom.commutes a).symm }
  refine ⟨K, inferInstance, inferInstance, F, fromBase, c.ι, hc', ?_⟩
  intro P
  refine ⟨RingHom.etale_algebraMap.mpr P.etale, ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact P.toTarget.commutes a

end CommAlgCat.IndEtale

namespace RingHom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition on a common carrier universe, using the finite-presentation
factorization criterion and the existing small index of étale models. -/
theorem IndEtale.comp_sameUniverse
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : f.IndEtale) (hg : g.IndEtale) :
    (g.comp f).IndEtale := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra R T := (g.comp f).toAlgebra
  have hf' : ind.{u} CommRingCat.etale (CommRingCat.ofHom f) :=
    IndEtale.Raw.algebraMap_iff.mpr hf
  have hg' : ind.{u} CommRingCat.etale (CommRingCat.ofHom g) :=
    IndEtale.Raw.algebraMap_iff.mpr hg
  apply IndEtale.Raw.algebraMap_iff.mp
  apply CommAlgCat.IndEtale.ind_of_etale_factorizations
  intro P _ a
  obtain ⟨W, b, c, hbc, hEt⟩ := CommRingCat.etale_ind_comp_factorization
    (CommRingCat.ofHom f) (CommRingCat.ofHom g) hf' hg'
    (CommRingCat.ofHom (algebraMap R P)) (CommRingCat.ofHom a.toRingHom)
    (RingHom.finitePresentation_algebraMap.mpr inferInstance) (by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      exact a.commutes r)
  letI : Algebra R W := (b.hom.comp (algebraMap R P)).toAlgebra
  let b' : P →ₐ[R] W :=
    { toRingHom := b.hom
      commutes' := fun _ => rfl }
  let c' : W →ₐ[R] T :=
    { toRingHom := c.hom
      commutes' := fun r =>
        (congrArg (fun h => h.hom (algebraMap R P r)) hbc).trans (a.commutes r) }
  refine ⟨CommAlgCat.of R W, b', c', ?_, ?_⟩
  · apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom hbc
  · exact hEt

namespace IndEtale.Raw

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

/-- Composition of arbitrary-size ind-etale presentations. The input index
universes are independent of the ring universes. Finite-presentation descent
and flattening give an index universe bounded by their maximum. -/
theorem comp
    (f : A →+* B) (g : B →+* C)
    (hf : RingHom.IndEtale.Raw.{u, v, uA} f)
    (hg : RingHom.IndEtale.Raw.{v, w, uB} g) :
    RingHom.IndEtale.Raw.{u, w, max uA uB} (g.comp f) := sorry

end

end IndEtale.Raw

namespace IndEtale

section

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

/-- A composite of ind-etale ring maps is ind-etale. -/
@[stacks 0BSI "ind-etale composition"]
theorem comp (f : A →+* B) (g : B →+* C)
    (hf : f.IndEtale) (hg : g.IndEtale) :
    (g.comp f).IndEtale := sorry

/-- If `f` and `g.comp f` are ind-etale, then the comparison map `g` is
ind-etale. -/
@[stacks 08HS "ind-etale comparison over a common base"]
theorem of_comp (f : A →+* B) (g : B →+* C)
    (hf : f.IndEtale) (hgf : (g.comp f).IndEtale) :
    g.IndEtale := sorry

end

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- Ind-etaleness transports along an algebra equivalence of targets. -/
theorem mapAlgEquiv (e : A ≃ₐ[R] B) (hA : (algebraMap R A).IndEtale) :
    (algebraMap R B).IndEtale := sorry

end

end IndEtale

namespace IndEtale

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- If `A` and `B` are ind-etale algebras over `R`, then `B` is ind-etale
over `A`. -/
theorem of_over_common_base
    (hA : (algebraMap R A).IndEtale)
    (hB : (algebraMap R B).IndEtale) :
    (algebraMap A B).IndEtale := sorry

end

end IndEtale

namespace IndEtale.Raw

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]

/-- An arbitrary-size ind-etale presentation transports along an algebra
equivalence of targets, keeping the same index universe. -/
theorem mapAlgEquiv (e : A ≃ₐ[R] B)
    (hA : RingHom.IndEtale.Raw.{u, u, uA} (algebraMap R A)) :
    RingHom.IndEtale.Raw.{u, u, uA} (algebraMap R B) := sorry

end

end IndEtale.Raw

namespace IndEtale.Raw

section

variable {R : Type u} {A : Type v} {B : Type w}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- An arbitrary-size ind-etale presentation descends to the comparison map
between two ind-etale algebras over a common base. Choosing finite-stage
factorizations and their compatibility refinements bounds the index universe
by the maximum of the two input index universes. -/
theorem of_over_common_base
    (hA : RingHom.IndEtale.Raw.{u, v, uA} (algebraMap R A))
    (hB : RingHom.IndEtale.Raw.{u, w, uB} (algebraMap R B)) :
    RingHom.IndEtale.Raw.{v, w, max uA uB} (algebraMap A B) := sorry

end

end IndEtale.Raw

end RingHom
