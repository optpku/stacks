module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.RingTheory.Etale.QuotientLift

/-!
# Extending étale morphisms

This file concerns extension of affine étale morphisms from closed subschemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Etale

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- An affine étale morphism over an affine closed subscheme extends to an affine étale
morphism over the ambient affine scheme, and its pullback is isomorphic to the original
morphism over the closed subscheme. -/
theorem exists_affine_extension_of_closedImmersion
    {X Z Z' : Scheme.{u}} (i : Z ⟶ X)
    [IsAffine X] [IsAffine Z] [IsClosedImmersion i]
    (g : Z' ⟶ Z) [IsAffine Z'] [Etale g] :
    ∃ (X' : Scheme.{u}) (_ : IsAffine X') (f : X' ⟶ X) (_ : Etale f),
      Nonempty (Over.mk g ≅ Over.mk (pullback.fst i f)) := by
  classical
  let R := Γ(X, ⊤)
  haveI : IsClosedImmersion (i ≫ X.isoSpec.hom) := inferInstance
  obtain ⟨I, eZ, hi⟩ :=
    (IsClosedImmersion.Spec_iff (f := i ≫ X.isoSpec.hom)).mp inferInstance
  let B := Γ(Z', ⊤)
  let φ : CommRingCat.of (R ⧸ I) ⟶ B :=
    Spec.preimage (Z'.isoSpec.inv ≫ g ≫ eZ.hom)
  have hφ : Spec.map φ = Z'.isoSpec.inv ≫ g ≫ eZ.hom :=
    Spec.map_preimage _
  letI : Algebra (R ⧸ I) B := φ.hom.toAlgebra
  haveI : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  letI : Algebra.Etale (R ⧸ I) B :=
    ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mp inferInstance).toAlgebra
  obtain ⟨S, hS, hRS, hEt, ⟨e⟩⟩ := Algebra.Etale.exists_lift_of_quotient (Sbar := B) I
  letI := hS
  letI := hRS
  letI := hEt
  let Q := R ⧸ I
  let T := Q ⊗[R] S
  let E : T ≃ₐ[Q] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.trans e
  let eB : Z' ≅ Spec (CommRingCat.of T) :=
    Z'.isoSpec ≪≫ Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  let f₀ : Spec (CommRingCat.of S) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R S))
  let f : Spec (CommRingCat.of S) ⟶ X := f₀ ≫ X.isoSpec.inv
  haveI : Etale f₀ :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have H : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap Q T)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) f₀ := by
    apply (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) f₀).of_iso
      (pullbackSpecIso R Q S) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [f₀, Q, T, Iso.refl_hom, Category.comp_id] using (pullbackSpecIso_hom_fst' R Q S).symm
    · simpa only [f₀, Q, T, Iso.refl_hom, Category.comp_id, AlgHom.toRingHom_eq_coe] using (pullbackSpecIso_hom_snd R Q S).symm
    · simp
    · simp
  have heB : eB.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Q T)) =
      g ≫ eZ.hom := by
    change (Z'.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Q T)) = _
    rw [Category.assoc, ← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap Q T) ≫
        CommRingCat.ofHom E.toRingHom = φ := by
      ext x
      exact E.commutes x
    rw [he, hφ]
    simp
  let c : Z' ⟶ Spec (CommRingCat.of S) :=
    eB.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom)
  have H' : IsPullback g c i f := by
    apply H.of_iso' eB eZ (Iso.refl _) X.isoSpec
    · exact heB
    · simp [c]
    · simpa only [Q, Ideal.Quotient.algebraMap_eq] using hi.symm
    · simp [f]
  exact ⟨Spec (CommRingCat.of S), inferInstance, f, inferInstance,
    ⟨Over.isoMk H'.isoPullback (by exact H'.isoPullback_hom_fst)⟩⟩

/-- An affine étale extension together with its specified reduction over the closed
subscheme. The construction below takes a presentation and lifted equations. -/
structure AffineLiftData {Z X : Scheme.{u}} (i : Z ⟶ X) (Y : Over Z) where
  /-- The scheme upstairs. -/
  X' : Scheme.{u}
  /-- The scheme upstairs is affine. -/
  affine : IsAffine X'
  /-- The structure morphism upstairs. -/
  f : X' ⟶ X
  /-- The structure morphism is étale. -/
  etale : Etale f
  /-- Reduction recovers the prescribed scheme, over the closed subscheme. -/
  iso : Over.mk Y.hom ≅ Over.mk (pullback.fst i f)

/-- The full affine lift datum is inhabited by the proved quotient-lifting construction. -/
theorem nonempty_affineLiftData
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsAffine Z] [IsAffine X]
    [IsClosedImmersion i] (Y : Over Z) [IsAffine Y.left] [Etale Y.hom] :
    Nonempty (AffineLiftData i Y) := by
  obtain ⟨X', hX', f, hf, ⟨e⟩⟩ := exists_affine_extension_of_closedImmersion i Y.hom
  exact ⟨⟨X', hX', f, hf, e⟩⟩

/-- The canonical quotient of global sections defined by the closed immersion. -/
abbrev affineLiftBase {Z X : Scheme.{u}} (i : Z ⟶ X) :=
  Γ(X, ⊤) ⧸ RingHom.ker i.appTop.hom

/-- The reduced algebra structure is induced by the actual restriction maps. -/
instance affineLiftAlgebra {Z X : Scheme.{u}} (i : Z ⟶ X) (Y : Over Z) :
    Algebra (affineLiftBase i) Γ(Y.left, ⊤) :=
  (Y.hom.appTop.hom.comp i.appTop.hom.kerLift).toAlgebra

/-- Finite equations for an affine lift, rather than an already chosen lift object. -/
structure AffineLiftEquations {Z X : Scheme.{u}} (i : Z ⟶ X) (Y : Over Z) where
  n : ℕ
  m : ℕ
  presentation : Algebra.SubmersivePresentation (affineLiftBase i) Γ(Y.left, ⊤) (Fin n) (Fin m)
  dimension_eq_zero : presentation.dimension = 0
  equations : Fin m → MvPolynomial (Fin n) Γ(X, ⊤)
  map_equations : ∀ j,
    MvPolynomial.map (algebraMap Γ(X, ⊤) (affineLiftBase i)) (equations j) =
      presentation.relation j

/-- Presentations and coefficient lifts exist; this theorem selects them only in Prop. -/
theorem nonempty_affineLiftEquations
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsAffine Z] [IsAffine X]
    [IsClosedImmersion i] (Y : Over Z) [IsAffine Y.left] [Etale Y.hom] :
    Nonempty (AffineLiftEquations i Y) := by
  classical
  have hk : Function.Bijective i.appTop.hom.kerLift :=
    ⟨i.appTop.hom.kerLift_injective, Ideal.Quotient.lift_surjective_of_surjective _ _
      (IsClosedImmersion.isAffine_surjective_of_isAffine i).2⟩
  have hY : Y.hom.appTop.hom.Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp inferInstance
  letI : Algebra.Etale (affineLiftBase i) Γ(Y.left, ⊤) :=
    RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective hk) hY
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0
      (affineLiftBase i) Γ(Y.left, ⊤) :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out
      (n := 0) (R := affineLiftBase i) (S := Γ(Y.left, ⊤))
  letI := hσ
  letI := hι
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite σ
  let P' := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  have hd : P'.dimension = 0 := by simpa [P'] using hP
  have hs := MvPolynomial.map_surjective (σ := Fin (Fintype.card ι))
    (Ideal.Quotient.mk (RingHom.ker i.appTop.hom)) Ideal.Quotient.mk_surjective
  choose f hf using fun j ↦ hs (P'.relation j)
  exact ⟨⟨_, _, P', hd, f, hf⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 4096 in
/-- An affine lift from a specified finite presentation and specified lifted equations.
The quotient base is the kernel quotient of the actual map on global sections. -/
noncomputable def affineLiftData
    {Z X : Scheme.{u}} (i : Z ⟶ X) [IsAffine Z] [IsAffine X]
    [IsClosedImmersion i] (Y : Over Z) [IsAffine Y.left] [Etale Y.hom]
    {ι σ : Type} [Finite ι] [Fintype σ] [DecidableEq σ]
    (P : Algebra.SubmersivePresentation (affineLiftBase i) Γ(Y.left, ⊤) ι σ)
    (hdim : P.dimension = 0) (f : σ → MvPolynomial ι Γ(X, ⊤))
    (hf : ∀ j, MvPolynomial.map (algebraMap Γ(X, ⊤) (affineLiftBase i)) (f j) =
      P.relation j) : AffineLiftData i Y := by
  classical
  let R := Γ(X, ⊤)
  let I := RingHom.ker i.appTop.hom
  let Q := affineLiftBase i
  let B := Γ(Y.left, ⊤)
  letI : Algebra R B :=
    ((algebraMap Q B).comp (algebraMap R Q)).toAlgebra
  letI : IsScalarTower R Q B := IsScalarTower.of_algebraMap_eq' rfl
  let eQ : Q ≃+* Γ(Z, ⊤) := RingEquiv.ofBijective i.appTop.hom.kerLift
    ⟨i.appTop.hom.kerLift_injective,
      Ideal.Quotient.lift_surjective_of_surjective _ _
        (IsClosedImmersion.isAffine_surjective_of_isAffine i).2⟩
  let eZ : Z ≅ Spec (CommRingCat.of Q) :=
    Z.isoSpec ≪≫ Scheme.Spec.mapIso eQ.toCommRingCatIso.op
  let S := Algebra.Etale.QuotientLift.Lift f P.map
  letI : Algebra.Etale R S :=
    Algebra.Etale.QuotientLift.lift_etale f P.map P.map_inj hdim
  let T := Q ⊗[R] S
  let E : T ≃ₐ[Q] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).symm.trans
      (Algebra.Etale.QuotientLift.reductionEquiv I P f hf)
  let eB : Y.left ≅ Spec (CommRingCat.of T) :=
    Y.left.isoSpec ≪≫ Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  let f₀ : Spec (CommRingCat.of S) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g : Spec (CommRingCat.of S) ⟶ X := f₀ ≫ X.isoSpec.inv
  haveI : Etale f₀ :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
      (RingHom.etale_algebraMap.mpr inferInstance)
  have H : IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap Q T)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) f₀ := by
    apply (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap R Q))) f₀).of_iso
      (pullbackSpecIso R Q S) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa only [f₀, Q, T, Iso.refl_hom, Category.comp_id] using
        (pullbackSpecIso_hom_fst' R Q S).symm
    · simpa only [f₀, Q, T, Iso.refl_hom, Category.comp_id, AlgHom.toRingHom_eq_coe] using
        (pullbackSpecIso_hom_snd R Q S).symm
    · simp
    · simp
  have heB : eB.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Q T)) =
      Y.hom ≫ eZ.hom := by
    change (Y.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom E.toRingHom)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Q T)) = _
    rw [Category.assoc, ← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap Q T) ≫
        CommRingCat.ofHom E.toRingHom =
        CommRingCat.ofHom eQ.toRingHom ≫ Y.hom.appTop := by
      ext x
      exact E.commutes x
    rw [he, Spec.map_comp]
    simp [eZ, Scheme.isoSpec_hom_naturality_assoc]
  let c : Y.left ⟶ Spec (CommRingCat.of S) :=
    eB.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom)
  have H' : IsPullback Y.hom c i g := by
    apply H.of_iso' eB eZ (Iso.refl _) X.isoSpec
    · exact heB
    · simp [c]
    · change eZ.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R Q)) =
        i ≫ X.isoSpec.hom
      simp only [eZ, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
        Quiver.Hom.unop_op, Category.assoc, ← Spec.map_comp]
      have he : CommRingCat.ofHom (algebraMap R Q) ≫
          eQ.toCommRingCatIso.hom = i.appTop := by ext x; rfl
      rw [he]
      exact Scheme.isoSpec_hom_naturality i
    · simp [g]
  exact ⟨Spec (CommRingCat.of S), inferInstance, g, inferInstance,
    Over.isoMk H'.isoPullback H'.isoPullback_hom_fst⟩

namespace AffineLiftData

variable {Z X : Scheme.{u}} {i : Z ⟶ X} {Y : Over Z} (D : AffineLiftData i Y)

/-- The lifted object of the small étale site. -/
def obj : X.Etale := by
  letI := D.etale
  exact Scheme.Etale.mk D.f

@[simp]
theorem obj_left : D.obj.left = D.X' := rfl

@[simp]
theorem obj_hom : D.obj.hom = D.f := rfl

/-- The lifted small-étale object is affine. -/
theorem obj_isAffine : IsAffine D.obj.left := D.affine

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison in the orientation used by small-étale base change. -/
noncomputable def pullbackIso [Etale Y.hom] :
    (Scheme.smallEtalePullback i).obj D.obj ≅ Scheme.Etale.mk Y.hom :=
  MorphismProperty.Over.isoMk
    (pullbackSymmetry D.f i ≪≫ (Over.forget Z).mapIso D.iso.symm) (by
      change ((pullbackSymmetry D.f i).hom ≫ D.iso.inv.left) ≫ Y.hom =
        pullback.snd D.f i
      calc
        _ = (pullbackSymmetry D.f i).hom ≫ (D.iso.inv.left ≫ Y.hom) :=
          Category.assoc _ _ _
        _ = (pullbackSymmetry D.f i).hom ≫ pullback.fst i D.f :=
          congrArg ((pullbackSymmetry D.f i).hom ≫ ·) D.iso.inv.w
        _ = _ := by simp)

@[reassoc (attr := simp)]
theorem pullbackIso_hom_w [Etale Y.hom] :
    D.pullbackIso.hom.left ≫ Y.hom = pullback.snd D.f i :=
  D.pullbackIso.hom.w

@[reassoc (attr := simp)]
theorem pullbackIso_inv_w [Etale Y.hom] :
    D.pullbackIso.inv.left ≫ pullback.snd D.f i = Y.hom :=
  D.pullbackIso.inv.w

@[reassoc (attr := simp)]
theorem pullbackIso_hom_inv_id [Etale Y.hom] :
    D.pullbackIso.hom.left ≫ D.pullbackIso.inv.left = 𝟙 _ :=
  ((Scheme.Etale.forget Z ⋙ Over.forget Z).mapIso D.pullbackIso).hom_inv_id

@[reassoc (attr := simp)]
theorem pullbackIso_inv_hom_id [Etale Y.hom] :
    D.pullbackIso.inv.left ≫ D.pullbackIso.hom.left = 𝟙 _ :=
  ((Scheme.Etale.forget Z ⋙ Over.forget Z).mapIso D.pullbackIso).inv_hom_id

end AffineLiftData

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- For a closed immersion and two schemes étale over the ambient scheme, every
morphism after pullback is induced by a span whose first leg pulls back to an
isomorphism. -/
theorem exists_extension_of_closedImmersion
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (U U' : X.Etale)
    (h : (Scheme.smallEtalePullback i).obj U ⟶
      (Scheme.smallEtalePullback i).obj U') :
    ∃ (W : X.Etale) (a : W ⟶ U) (b : W ⟶ U')
      (e : (Scheme.smallEtalePullback i).obj W ≅
        (Scheme.smallEtalePullback i).obj U),
      e.hom = (Scheme.smallEtalePullback i).map a ∧
        h = e.inv ≫ (Scheme.smallEtalePullback i).map b := by
  classical
  let F := Scheme.smallEtalePullback i
  let V := (F.obj U).left
  let p : V ⟶ U.left := pullback.fst U.hom i
  let q : V ⟶ Z := pullback.snd U.hom i
  let M := pullback U.hom U'.hom
  let m : M ⟶ U.left := pullback.fst U.hom U'.hom
  let n : M ⟶ U'.left := pullback.snd U.hom U'.hom
  let γ : V ⟶ M := pullback.lift p
    (h.left ≫ pullback.fst U'.hom i) (by
      have hw : h.left ≫ pullback.snd U'.hom i = q := h.w
      calc
        p ≫ U.hom = q ≫ i := pullback.condition
        _ = h.left ≫ (pullback.snd U'.hom i ≫ i) := by
          rw [← Category.assoc, hw]
        _ = h.left ≫ (pullback.fst U'.hom i ≫ U'.hom) := by
          rw [pullback.condition]
        _ = _ := (Category.assoc _ _ _).symm)
  let N := pullback m p
  let j : N ⟶ M := pullback.fst m p
  let t : N ⟶ V := pullback.snd m p
  let k : V ⟶ N := pullback.lift γ (𝟙 V) (by simp [γ, m])
  have hkt : k ≫ t = 𝟙 V := by simp [k, t]
  haveI : Etale m := inferInstanceAs (Etale (pullback.fst U.hom U'.hom))
  haveI : Etale t := inferInstanceAs (Etale (pullback.snd m p))
  haveI : IsClosedImmersion p :=
    inferInstanceAs (IsClosedImmersion (pullback.fst U.hom i))
  haveI : IsClosedImmersion j :=
    inferInstanceAs (IsClosedImmersion (pullback.fst m p))
  haveI : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    rw [MorphismProperty.hasOfPostcompProperty_iff_le_diagonal]
    intro A B f hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  haveI : IsOpenImmersion k :=
    MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale) k t
      inferInstance (hkt ▸ inferInstance)
  obtain ⟨O, hO, hOk⟩ := j.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp
    k.isOpenEmbedding.isOpen_range
  let Ω : M.Opens := ⟨O, hO⟩
  have hγ : Set.range γ ⊆ Set.range Ω.ι := by
    rintro _ ⟨v, rfl⟩
    refine ⟨⟨γ v, ?_⟩, rfl⟩
    have hv : j (k v) ∈ O := by
      change k v ∈ j ⁻¹' O
      rw [hOk]
      exact ⟨v, rfl⟩
    have hkj : k ≫ j = γ := pullback.lift_fst _ _ _
    change γ v ∈ O
    simpa only [← Scheme.Hom.comp_apply, hkj] using hv
  let c : V ⟶ Ω := IsOpenImmersion.lift Ω.ι γ hγ
  have hc : c ≫ Ω.ι = γ := IsOpenImmersion.lift_fac _ _ _
  have hk : IsPullback c k Ω.ι j := by
    apply IsOpenImmersion.isPullback c k Ω.ι j
    · simpa [k, j] using hc.symm
    · apply TopologicalSpace.Opens.ext
      simpa [Ω] using hOk
  have hca : IsPullback c (𝟙 V) (Ω.ι ≫ m) p := by
    have H : IsPullback c (k ≫ t) (Ω.ι ≫ m) p :=
      hk.paste_vert (IsPullback.of_hasPullback m p)
    simpa only [hkt] using H
  have hcz : IsPullback c q (Ω.ι ≫ m ≫ U.hom) i := by
    simpa only [Category.id_comp, Category.assoc] using
      (hca.flip.paste_horiz (IsPullback.of_hasPullback U.hom i).flip).flip
  let W : X.Etale := Scheme.Etale.mk (Ω.ι ≫ m ≫ U.hom)
  let a : W ⟶ U := MorphismProperty.Over.homMk (Ω.ι ≫ m)
  let b : W ⟶ U' := MorphismProperty.Over.homMk (Ω.ι ≫ n) (by
    simp only [Category.assoc]
    exact congrArg (Ω.ι ≫ ·) (pullback.condition (f := U.hom) (g := U'.hom)).symm)
  let e : F.obj W ≅ F.obj U := MorphismProperty.Over.isoMk hcz.isoPullback.symm
    (by exact hcz.isoPullback_inv_snd)
  let d : F.obj U ⟶ F.obj W := e.inv
  have hcm : c ≫ (Ω.ι ≫ m) = p := by
    rw [← Category.assoc, hc]
    exact pullback.lift_fst _ _ _
  have hcn : c ≫ (Ω.ι ≫ n) = h.left ≫ pullback.fst U'.hom i := by
    rw [← Category.assoc, hc]
    exact pullback.lift_snd _ _ _
  have hda : d ≫ F.map a = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    change hcz.isoPullback.hom ≫ pullback.lift
      (pullback.fst (Ω.ι ≫ m ≫ U.hom) i ≫ (Ω.ι ≫ m)) (pullback.snd (Ω.ι ≫ m ≫ U.hom) i) _ = 𝟙 V
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst, Category.id_comp,
        hcz.isoPullback_hom_fst_assoc, p] using hcm
    · simpa only [Category.assoc, pullback.lift_snd, Category.id_comp, q] using
        hcz.isoPullback_hom_snd
  have hdb : d ≫ F.map b = h := by
    apply MorphismProperty.Over.Hom.ext
    change hcz.isoPullback.hom ≫ pullback.lift
      (pullback.fst (Ω.ι ≫ m ≫ U.hom) i ≫ (Ω.ι ≫ n)) (pullback.snd (Ω.ι ≫ m ≫ U.hom) i) _ = h.left
    apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst,
        hcz.isoPullback_hom_fst_assoc] using hcn
    · rw [Category.assoc, pullback.lift_snd, hcz.isoPullback_hom_snd]
      exact h.w.symm
  refine ⟨W, a, b, e, ?_, ?_⟩
  · apply (cancel_epi d).mp
    simpa [d] using hda.symm
  · exact hdb.symm

end AlgebraicGeometry.Etale
