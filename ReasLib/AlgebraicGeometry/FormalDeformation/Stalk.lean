module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import ReasLib.RingTheory.Henselian.Pair.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion

/-!
# Stalk functor of scheme deformations

A point `p` of a scheme `X` over `k` induces a functor of deformation
categories sending a deformation `(A, Y)` of `X` to the stalk pair
`(A, Y.scheme.presheaf.stalk (schemeHom p))` over `X.presheaf.stalk p`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor IsLocalRing RingPairCat
open scoped BasedFunctor
open scoped TensorProduct

noncomputable section

universe u

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

private theorem stalkFlatAlgebraHom_ext {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ]
    [Field k] [Algebra Λ k] [Module.Finite Λ k] {Q P : FlatAlgebraCat Λ k}
    (f g : Q ⟶ P) (hb : f.baseHom = g.baseHom)
    (hr : f.toRingHom = g.toRingHom) : f = g := by
  rcases f with ⟨fb, fr, hf⟩
  rcases g with ⟨gb, gr, hg⟩
  change fb = gb at hb
  change fr = gr at hr
  subst gb
  subst gr
  cases hf
  cases hg
  rfl

private theorem stalkMap_eqToHom {S T : Scheme.{u}} (f g : S ⟶ T)
    (h : f = g) (p : S) :
    f.stalkMap p = eqToHom (congrArg (fun x ↦ T.presheaf.stalk x)
      (congrArg (fun h ↦ h p) h)) ≫ g.stalkMap p := by
  subst g
  simp

private theorem stalkMap_comp_transport {R S T : Scheme.{u}}
    (f : S ⟶ R) (g : T ⟶ S) (t : T) (s : S) (r : R)
    (hs : s = g t) (hr : r = f s) :
    eqToHom (congrArg (fun x ↦ R.presheaf.stalk x)
      (hr.trans (congrArg (fun x ↦ f x) hs))) ≫ (g ≫ f).stalkMap t =
      (eqToHom (congrArg (fun x ↦ R.presheaf.stalk x) hr) ≫ f.stalkMap s) ≫
      (eqToHom (congrArg (fun x ↦ S.presheaf.stalk x) hs) ≫ g.stalkMap t) := by
  subst r
  subst s
  simp [Scheme.Hom.stalkMap_comp]

private theorem structureStalkMap_commutes {R S : CommRingCat.{u}} {X Y : Scheme.{u}}
    (hX : X ⟶ Spec R) (hY : Y ⟶ Spec S) (b : R ⟶ S) (f : Y ⟶ X)
    (h : f ≫ hX = hY ≫ Spec.map b) (y : Y) :
    (Scheme.ΓSpecIso R).inv ≫ hX.appTop ≫ X.presheaf.germ ⊤ (f y) trivial ≫
        f.stalkMap y =
      b ≫ (Scheme.ΓSpecIso S).inv ≫ hY.appTop ≫ Y.presheaf.germ ⊤ y trivial := by
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫ (f ≫ hX).appTop ≫
        Y.presheaf.germ ⊤ y trivial := by
      simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Hom.germ_stalkMap]
      rfl
    _ = _ := by
      rw [h, Scheme.Hom.comp_appTop]
      simp only [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]

private theorem germ_eqToHom {X : Scheme.{u}} (p q : X) (h : p = q) :
    X.presheaf.germ ⊤ p trivial ≫
      eqToHom (congrArg (fun x ↦ X.presheaf.stalk x) h) =
      X.presheaf.germ ⊤ q trivial := by
  subst q
  simp

/-- The Artinian base of a pair `(A, Y)` acts on the structure-sheaf stalk at
any point of `Y` via `ΓSpecIso.inv ≫ structureHom.appTop ≫ germ`. -/
@[reducible] def instAlgebra_structureStalk (Y : FlatSchemeCat Λ k) (y : Y.scheme) :
    Algebra Y.base.carrier (Y.scheme.presheaf.stalk y : Type u) :=
  ((Scheme.ΓSpecIso (CommRingCat.of Y.base.carrier)).inv ≫
      Y.structureHom.appTop ≫ Y.scheme.presheaf.germ ⊤ y trivial).hom.toAlgebra

/-- Modulo the nilpotent maximal ideal of `B`, the tensor product is generated
by the right factor. Thus a tensor map is local if its restriction there is local. -/
private theorem stalkTensorMap_isLocalHom
    {A B R S : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [Algebra A B] [Algebra A R] [IsLocalRing B] [IsArtinianRing B]
    (hres : Function.Surjective ((residue B).comp (algebraMap A B)))
    (t : B ⊗[A] R →+* S)
    (ht : IsLocalHom (t.comp Algebra.TensorProduct.includeRight.toRingHom)) :
    IsLocalHom t := by
  let a : R →+* B ⊗[A] R := Algebra.TensorProduct.includeRight.toRingHom
  let J := (maximalIdeal B).map (algebraMap B (B ⊗[A] R))
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal B) := by
    rw [← jacobson_eq_maximalIdeal (⊥ : Ideal B) bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  have hJ : J ^ n = ⊥ := by
    dsimp only [J]
    rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]
  let e : ResidueField B ⊗[A] R ≃ₐ[A] (B ⊗[A] R) ⧸ J :=
    Algebra.TensorProduct.quotientTensorEquiv A R B (maximalIdeal B)
  have hsurj : Function.Surjective (fun r ↦ Ideal.Quotient.mk J (a r)) := by
    intro x
    obtain ⟨d, hd⟩ := e.surjective x
    obtain ⟨r, hr⟩ := Algebra.TensorProduct.includeRight_surjective
      (R := A) (S := ResidueField B) (T := R) hres d
    refine ⟨r, ?_⟩
    have he : e ((Algebra.TensorProduct.includeRight :
        R →ₐ[A] ResidueField B ⊗[A] R) r) = Ideal.Quotient.mk J (a r) := by
      rfl
    exact he.symm.trans ((congrArg e hr).trans hd)
  letI := ht
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨r, hr⟩ := hsurj (Ideal.Quotient.mk J x)
  change Ideal.Quotient.mk J (a r) = Ideal.Quotient.mk J x at hr
  have hm : a r - x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [_root_.map_sub, hr, sub_self])
  have hnil : IsNilpotent (a r - x) := ⟨n, by
    have h := Ideal.pow_mem_pow hm n
    rwa [hJ, Ideal.mem_bot] at h⟩
  have himg : IsUnit (t (a r)) := by
    have h := (hnil.map t).isUnit_add_left_of_commute hx (Commute.all _ _)
    simpa only [_root_.map_sub, ← add_sub_assoc, add_sub_cancel_left] using h
  have hrunit : IsUnit r := IsLocalHom.map_nonunit (f := t.comp a) r himg
  have h := hnil.neg.isUnit_add_left_of_commute (hrunit.map a) (Commute.all _ _)
  simpa only [neg_sub, ← add_sub_assoc, add_sub_cancel_left] using h

/-- Residue compatibility identifies the induced residue-field map with an
isomorphism, so the composite to the target residue field is surjective. -/
private theorem stalkBase_residueMap_surjective {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    Function.Surjective ((residue B.carrier).comp f.hom.toRingHom) := by
  letI := f.isLocalHom
  intro z
  obtain ⟨r, hr⟩ := A.residueFieldIso.surjective (B.residueFieldIso z)
  obtain ⟨a, ha⟩ := residue_surjective (R := A.carrier) r
  refine ⟨a, ?_⟩
  have hc := congrArg (fun g ↦ g (residue A.carrier a)) f.residue_compat
  change B.residueFieldIso (ResidueField.mapAlgHom f.hom (residue A.carrier a)) =
      A.residueFieldIso (residue A.carrier a) at hc
  rw [ResidueField.mapAlgHom_residue, ha, hr] at hc
  exact B.residueFieldIso.injective hc

/-- The stored action on a stalk is the ring map of its morphism to the base. -/
private theorem structureStalk_fromSpec (Y : FlatSchemeCat Λ k) (y : Y.scheme) :
    Y.scheme.fromSpecStalk y ≫ Y.structureHom =
      Spec.map (CommRingCat.ofHom
        (@algebraMap _ _ _ _ (FlatSchemeCat.instAlgebra_structureStalk Y y))) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,
    Spec.fromSpecStalk_eq, ← Spec.map_comp]
  congr 1
  rw [Category.assoc, Scheme.Hom.germ_stalkMap]
  rfl

set_option maxRecDepth 2000 in
/-- The stalk comparison for an Artinian base change is invertible. Locality
of the tensor map lets the scheme pullback supply its inverse on stalks. -/
private theorem stalkTensorMap_bijective (Y Z : FlatSchemeCat Λ k) (f : Y ⟶ Z)
    (z : Z.scheme) (y : Y.scheme) (hy : y = f.schemeHom z) :
    letI := f.baseHom.hom.toRingHom.toAlgebra
    letI := FlatSchemeCat.instAlgebra_structureStalk Y y
    letI := FlatSchemeCat.instAlgebra_structureStalk Z z
    ∀ t : Z.base.carrier ⊗[Y.base.carrier] (Y.scheme.presheaf.stalk y : Type u) →+*
        (Z.scheme.presheaf.stalk z : Type u),
      t.comp Algebra.TensorProduct.includeRight.toRingHom =
          (eqToHom (congrArg (fun x ↦ Y.scheme.presheaf.stalk x) hy) ≫
            f.schemeHom.stalkMap z).hom →
      t.comp Algebra.TensorProduct.includeLeftRingHom =
          algebraMap Z.base.carrier (Z.scheme.presheaf.stalk z) →
      Function.Bijective t := by
  subst y
  letI := f.baseHom.hom.toRingHom.toAlgebra
  letI := FlatSchemeCat.instAlgebra_structureStalk Y (f.schemeHom z)
  letI := FlatSchemeCat.instAlgebra_structureStalk Z z
  intro t hta htb
  simp only [eqToHom_refl, Category.id_comp] at hta
  let C := Z.base.carrier ⊗[Y.base.carrier]
    (Y.scheme.presheaf.stalk (f.schemeHom z) : Type u)
  let a : (Y.scheme.presheaf.stalk (f.schemeHom z) : Type u) →+* C :=
    Algebra.TensorProduct.includeRight.toRingHom
  let b : Z.base.carrier →+* C := Algebra.TensorProduct.includeLeftRingHom
  have ht : IsLocalHom (t.comp a) := by
    change IsLocalHom (t.comp Algebra.TensorProduct.includeRight.toRingHom)
    rw [hta]
    infer_instance
  letI := ht
  letI : IsLocalHom t := stalkTensorMap_isLocalHom (stalkBase_residueMap_surjective f.baseHom) t ht
  letI : IsLocalRing C := t.domain_isLocalRing
  letI : IsLocalHom a := isLocalHom_of_comp a t
  have hw : (Spec.map (CommRingCat.ofHom a) ≫
        Y.scheme.fromSpecStalk (f.schemeHom z)) ≫ Y.structureHom =
      Spec.map (CommRingCat.ofHom b) ≫ FlatSchemeCat.specMap f.baseHom := by
    dsimp only [FlatSchemeCat.specMap]
    rw [Category.assoc, structureStalk_fromSpec, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (congrArg CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm)
  let l : Spec (CommRingCat.of C) ⟶ Z.scheme := f.isPullback.lift
    (Spec.map (CommRingCat.ofHom a) ≫ Y.scheme.fromSpecStalk (f.schemeHom z))
    (Spec.map (CommRingCat.ofHom b)) hw
  have hl : l ≫ f.schemeHom = Spec.map (CommRingCat.ofHom a) ≫
      Y.scheme.fromSpecStalk (f.schemeHom z) := f.isPullback.lift_fst _ _ hw
  have hlb : l ≫ Z.structureHom = Spec.map (CommRingCat.ofHom b) :=
    f.isPullback.lift_snd _ _ hw
  have hca : CommRingCat.ofHom a ≫ CommRingCat.ofHom t = f.schemeHom.stalkMap z :=
    congrArg CommRingCat.ofHom hta
  have hcb : CommRingCat.ofHom b ≫ CommRingCat.ofHom t =
      CommRingCat.ofHom (algebraMap Z.base.carrier (Z.scheme.presheaf.stalk z)) :=
    congrArg CommRingCat.ofHom htb
  have htl : Spec.map (CommRingCat.ofHom t) ≫ l = Z.scheme.fromSpecStalk z := by
    apply f.isPullback.hom_ext
    · rw [Category.assoc, hl, ← Spec.map_comp_assoc, hca]
      exact Scheme.SpecMap_stalkMap_fromSpecStalk f.schemeHom
    · rw [Category.assoc, hlb, ← Spec.map_comp, hcb]
      exact (structureStalk_fromSpec Z z).symm
  have hp : l (closedPoint C) = z := by
    have h := congrArg (fun g : Spec (Z.scheme.presheaf.stalk z) ⟶ Z.scheme ↦
      g (closedPoint (Z.scheme.presheaf.stalk z))) htl
    simpa only [Scheme.Hom.comp_apply, Spec_closedPoint,
      Scheme.fromSpecStalk_closedPoint] using h
  let v : Z.scheme.presheaf.stalk z ⟶ CommRingCat.of C :=
    eqToHom (congrArg (fun x ↦ Z.scheme.presheaf.stalk x) hp.symm) ≫
      Scheme.stalkClosedPointTo l
  have hv : Spec.map v ≫ Z.scheme.fromSpecStalk z = l := by
    have he : ∀ (p q : Z.scheme) (h : p = q),
        Spec.map (eqToHom (congrArg (fun x ↦ Z.scheme.presheaf.stalk x) h)) ≫
          Z.scheme.fromSpecStalk p = Z.scheme.fromSpecStalk q := by
      intro p q h
      subst q
      simp
    simp only [v, Spec.map_comp, Category.assoc]
    rw [he z _ hp.symm]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  have hav : CommRingCat.ofHom a = f.schemeHom.stalkMap z ≫ v := by
    apply Spec.map_injective
    apply (cancel_mono (Y.scheme.fromSpecStalk (f.schemeHom z))).1
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hv, hl]
  have hbv : CommRingCat.ofHom b =
      CommRingCat.ofHom (algebraMap Z.base.carrier (Z.scheme.presheaf.stalk z)) ≫ v := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← structureStalk_fromSpec, ← Category.assoc, hv, hlb]
  have hleft : v.hom.comp t = RingHom.id C := by
    apply Algebra.TensorProduct.ringHom_ext
    · change v.hom.comp (t.comp b) = b
      rw [htb]
      exact (congrArg CommRingCat.Hom.hom hbv).symm
    · change v.hom.comp (t.comp a) = a
      rw [hta]
      exact (congrArg CommRingCat.Hom.hom hav).symm
  have hright : t.comp v.hom = RingHom.id (Z.scheme.presheaf.stalk z) := by
    have hc : v ≫ CommRingCat.ofHom t = 𝟙 (Z.scheme.presheaf.stalk z) := by
      apply Spec.map_injective
      apply (cancel_mono (Z.scheme.fromSpecStalk z)).1
      simp only [Spec.map_comp, Spec.map_id, Category.assoc]
      rw [hv, htl]
      exact (Category.id_comp _).symm
    exact congrArg CommRingCat.Hom.hom hc
  constructor
  · intro x y hxy
    have h := congrArg v.hom hxy
    change (v.hom.comp t) x = (v.hom.comp t) y at h
    rw [hleft] at h
    exact h
  · intro x
    exact ⟨v.hom x, DFunLike.congr_fun hright x⟩

variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
  (p : X)

/-- The structure morphism to the residue field induces a `k`-algebra structure
on the structure-sheaf stalk at `p`. -/
abbrev algebra_presheafStalk :
    Algebra k (X.presheaf.stalk p : Type u) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)).inv ≫
      hX.appTop ≫ X.presheaf.germ ⊤ p trivial).hom.toAlgebra

/-- The structure-sheaf stalk is flat over the residue field acting through the structure morphism. -/
theorem residueStalk_flat :
    @Module.Flat (ArtinianLocalAlgCat.residue Λ k).carrier
      (X.presheaf.stalk p : Type u) _ _
      (@Algebra.toModule _ _ _ _ (algebra_presheafStalk X hX p)) :=
  by
    letI := algebra_presheafStalk X hX p
    infer_instance

/-- The flat residue pair consists of the residue field and the structure-sheaf stalk. -/
def residueStalk : FlatAlgebraCat Λ k :=
  FlatAlgebraCat.of (ArtinianLocalAlgCat.residue Λ k)
    (X.presheaf.stalk p : Type u)
    (isAlgebra := algebra_presheafStalk X hX p)
    (isFlat := residueStalk_flat X hX p)

/-- `residueStalk` is based on the residue object of `C_Λ`. -/
theorem residueStalk_base :
    (residueStalk X hX p).base = ArtinianLocalAlgCat.residue Λ k :=
  rfl

/-- The algebra of `residueStalk` is the structure-sheaf stalk at `p`. -/
theorem residueStalk_algebra :
    (residueStalk X hX p).algebra = (X.presheaf.stalk p : Type u) :=
  rfl

/-- `residueStalk` as an object of the residue fibre of `FlatAlgebraCat.forget`. -/
def residueStalkObj :
    FlatAlgebraCat.forget.Fiber (ArtinianLocalAlgCat.residue Λ k) :=
  Fiber.mk
    (rfl : FlatAlgebraCat.forget.obj (residueStalk X hX p) =
      ArtinianLocalAlgCat.residue Λ k)

/-- The deformation category of a stalk is the slice over its residue pair. -/
abbrev stalkDeformationCategory :=
  Over (Fiber.fiberInclusion.obj (residueStalkObj X hX p))

/-- `stalkDeformationCategory` is the Over-slice of the residue pair `(k, O_{X, p})`. -/
theorem stalkDeformationCategory_spec :
    stalkDeformationCategory X hX p =
      Over (Fiber.fiberInclusion.obj (residueStalkObj X hX p)) :=
  rfl

variable [AlgebraicGeometry.Flat hX]

/-- The structure-sheaf stalk of a flat deformation is flat over its stored base. -/
theorem stalkObj_flat (ξ : deformationCategory Λ k X hX) :
    @Module.Flat ξ.left.base.carrier
      (ξ.left.scheme.presheaf.stalk (ξ.hom.schemeHom p) : Type u) _ _
      (@Algebra.toModule _ _ _ _
        (instAlgebra_structureStalk ξ.left (ξ.hom.schemeHom p))) := by
  let Y := ξ.left
  let y := ξ.hom.schemeHom p
  let R := CommRingCat.of Y.base.carrier
  let q := Y.structureHom y
  letI := (Spec R).presheaf.algebra_section_stalk (⟨q, trivial⟩ : (⊤ : (Spec R).Opens))
  letI := (isAffineOpen_top (X := Spec R)).isLocalization_stalk
    (⟨q, trivial⟩ : (⊤ : (Spec R).Opens))
  have hg : ((Spec R).presheaf.germ ⊤ q trivial).hom.Flat := by
    change (algebraMap Γ(Spec R, ⊤) ((Spec R).presheaf.stalk q)).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat _
      ((isAffineOpen_top (Spec R)).primeIdealOf
        (⟨q, trivial⟩ : (⊤ : (Spec R).Opens))).asIdeal.primeCompl
  have hi : (Scheme.ΓSpecIso R).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  letI : Flat Y.structureHom := Y.flatness
  have hf := Flat.stalkMap Y.structureHom y
  change RingHom.Flat (((Scheme.ΓSpecIso R).inv ≫ Y.structureHom.appTop ≫
    Y.scheme.presheaf.germ ⊤ y trivial).hom)
  have hc : (Scheme.ΓSpecIso R).inv ≫ Y.structureHom.appTop ≫
      Y.scheme.presheaf.germ ⊤ y trivial =
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ q trivial) ≫
        Y.structureHom.stalkMap y := by
    dsimp only [q]
    simp only [Category.assoc, Scheme.Hom.germ_stalkMap]
    rfl
  rw [hc, CommRingCat.hom_comp, CommRingCat.hom_comp]
  exact (hi.comp hg).comp hf

/-- The pair `(A, O_{Y, schemeHom p})` attached to a deformation. -/
def stalkObj (ξ : deformationCategory Λ k X hX) : FlatAlgebraCat Λ k :=
  FlatAlgebraCat.of ξ.left.base
    (ξ.left.scheme.presheaf.stalk (ξ.hom.schemeHom p) : Type u)
    (isAlgebra := instAlgebra_structureStalk ξ.left (ξ.hom.schemeHom p))
    (isFlat := stalkObj_flat X hX p ξ)

/-- `stalkObj` keeps the Artinian local base of the original deformation. -/
theorem stalkObj_base (ξ : deformationCategory Λ k X hX) :
    (stalkObj X hX p ξ).base = ξ.left.base :=
  rfl

/-- The algebra of `stalkObj` is the structure-sheaf stalk at the preimage of `p`. -/
theorem stalkObj_algebra (ξ : deformationCategory Λ k X hX) :
    (stalkObj X hX p ξ).algebra =
      (ξ.left.scheme.presheaf.stalk (ξ.hom.schemeHom p) : Type u) :=
  rfl

/-- The special-fibre stalk map commutes with the scalar maps of the deformation. -/
theorem stalkResidueHom_commutes (ξ : deformationCategory Λ k X hX) :
    (ξ.hom.schemeHom.stalkMap p).hom.comp
        (algebraMap (stalkObj X hX p ξ).base.carrier (stalkObj X hX p ξ).algebra) =
      (algebraMap (residueStalk X hX p).base.carrier (residueStalk X hX p).algebra).comp
        ξ.hom.baseHom.hom.toRingHom := by
  change (((Scheme.ΓSpecIso _).inv ≫ ξ.left.structureHom.appTop ≫
    ξ.left.scheme.presheaf.germ ⊤ (ξ.hom.schemeHom p) trivial) ≫
    ξ.hom.schemeHom.stalkMap p).hom =
    (CommRingCat.ofHom ξ.hom.baseHom.hom.toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫
      hX.appTop ≫ X.presheaf.germ ⊤ p trivial).hom
  exact congrArg CommRingCat.Hom.hom
    (structureStalkMap_commutes ξ.left.structureHom hX _ ξ.hom.schemeHom ξ.hom.isPullback.w p)

/-- The canonical tensor lift of the special-fibre stalk map is bijective. -/
theorem stalkResidueHom_isIso_tensor (ξ : deformationCategory Λ k X hX) :
    Function.Bijective (FlatAlgebraCat.canonicalTensorMap
      (Q := stalkObj X hX p ξ) (P := residueStalk X hX p)
      ξ.hom.baseHom (ξ.hom.schemeHom.stalkMap p).hom
      (stalkResidueHom_commutes X hX p ξ)) := by
  let Q := FlatSchemeCat.stalkObj X hX p ξ
  let P := FlatSchemeCat.residueStalk X hX p
  letI := FlatAlgebraCat.algebraAlong (Q := Q) (P := P) ξ.hom.baseHom
  letI := FlatAlgebraCat.compAlgebraAlong (Q := Q) (P := P) ξ.hom.baseHom
  letI : IsScalarTower Q.base.carrier P.base.carrier P.algebra :=
    IsScalarTower.of_algebraMap_eq' rfl
  let g : Q.algebra →ₐ[Q.base.carrier] P.algebra :=
    { (ξ.hom.schemeHom.stalkMap p).hom with
      commutes' := by
        intro r
        exact RingHom.ext_iff.mp (FlatSchemeCat.stalkResidueHom_commutes X hX p ξ) r }
  let t := AlgHom.liftEquiv Q.base.carrier P.base.carrier Q.algebra P.algebra g
  change Function.Bijective t
  apply stalkTensorMap_bijective ξ.left _ ξ.hom p _ rfl t.toRingHom
  · ext x
    change (1 : P.base.carrier) • g x = g x
    exact one_smul _ _
  · ext x
    exact t.commutes x

/-- The residue arrow `(A, O_{Y, schemeHom p}) ⟶ (k, O_{X, p})` induced by
`schemeHom.stalkMap` at `p`. -/
def stalkResidueHom (ξ : deformationCategory Λ k X hX) :
    stalkObj X hX p ξ ⟶ residueStalk X hX p :=
  FlatAlgebraCat.Hom.of ξ.hom.baseHom (ξ.hom.schemeHom.stalkMap p).hom
    (stalkResidueHom_commutes X hX p ξ)
    (stalkResidueHom_isIso_tensor X hX p ξ)

/-- `stalkResidueHom` keeps the underlying morphism of Artinian local algebras. -/
theorem stalkResidueHom_baseHom (ξ : deformationCategory Λ k X hX) :
    (stalkResidueHom X hX p ξ).baseHom = ξ.hom.baseHom :=
  rfl

/-- The transported stalk map of a deformation arrow commutes with its base map. -/
theorem stalkObjHom_commutes {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    (eqToHom
          (congrArg (fun x ↦ ξ.left.scheme.presheaf.stalk x)
            (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm) ≫
        φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom.comp
        (algebraMap (stalkObj X hX p ξ).base.carrier (stalkObj X hX p ξ).algebra) =
      (algebraMap (stalkObj X hX p η).base.carrier (stalkObj X hX p η).algebra).comp
        φ.left.baseHom.hom.toRingHom := by
  change ((Scheme.ΓSpecIso _).inv ≫ ξ.left.structureHom.appTop ≫
    ξ.left.scheme.presheaf.germ ⊤ (ξ.hom.schemeHom p) trivial ≫ eqToHom _ ≫
      φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom =
    (CommRingCat.ofHom φ.left.baseHom.hom.toRingHom ≫ (Scheme.ΓSpecIso _).inv ≫
      η.left.structureHom.appTop ≫
      η.left.scheme.presheaf.germ ⊤ (η.hom.schemeHom p) trivial).hom
  apply congrArg CommRingCat.Hom.hom
  rw [← Category.assoc (ξ.left.scheme.presheaf.germ ⊤ (ξ.hom.schemeHom p) trivial),
    germ_eqToHom]
  · exact structureStalkMap_commutes ξ.left.structureHom η.left.structureHom _ φ.left.schemeHom
      φ.left.isPullback.w (η.hom.schemeHom p)
  · exact (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm

/-- The canonical tensor lift of the transported stalk map is bijective. -/
theorem stalkObjHom_isIso_tensor {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    Function.Bijective (FlatAlgebraCat.canonicalTensorMap
      (Q := stalkObj X hX p ξ) (P := stalkObj X hX p η) φ.left.baseHom
      (eqToHom
          (congrArg (fun x ↦ ξ.left.scheme.presheaf.stalk x)
            (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm) ≫
        φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom
      (stalkObjHom_commutes X hX p φ)) := by
  let Q := FlatSchemeCat.stalkObj X hX p ξ
  let P := FlatSchemeCat.stalkObj X hX p η
  letI := FlatAlgebraCat.algebraAlong (Q := Q) (P := P) φ.left.baseHom
  letI := FlatAlgebraCat.compAlgebraAlong (Q := Q) (P := P) φ.left.baseHom
  letI : IsScalarTower Q.base.carrier P.base.carrier P.algebra :=
    IsScalarTower.of_algebraMap_eq' rfl
  let g : Q.algebra →ₐ[Q.base.carrier] P.algebra :=
    { (eqToHom
          (congrArg (fun x ↦ ξ.left.scheme.presheaf.stalk x)
            (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm) ≫
        φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom with
      commutes' := by
        intro r
        exact RingHom.ext_iff.mp (FlatSchemeCat.stalkObjHom_commutes X hX p φ) r }
  let t := AlgHom.liftEquiv Q.base.carrier P.base.carrier Q.algebra P.algebra g
  change Function.Bijective t
  apply stalkTensorMap_bijective ξ.left η.left φ.left (η.hom.schemeHom p)
    (ξ.hom.schemeHom p) (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm t.toRingHom
  · ext x
    change (1 : P.base.carrier) • g x = g x
    exact one_smul _ _
  · ext x
    exact t.commutes x

/-- A morphism of deformations of `X` induces the corresponding stalk map of
structure sheaves at the preimage of `p`. -/
def stalkObjHom {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    stalkObj X hX p ξ ⟶ stalkObj X hX p η :=
  FlatAlgebraCat.Hom.of φ.left.baseHom
    (eqToHom
          (congrArg (fun x ↦ ξ.left.scheme.presheaf.stalk x)
            (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm) ≫
        φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom
    (stalkObjHom_commutes X hX p φ)
    (stalkObjHom_isIso_tensor X hX p φ)

/-- `stalkObjHom` keeps the underlying morphism of Artinian local algebras. -/
theorem stalkObjHom_baseHom {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    (stalkObjHom X hX p φ).baseHom = φ.left.baseHom :=
  rfl

/-- Stalk maps of deformation arrows commute with the residue stalk arrows. -/
theorem stalkResidueHom_naturality {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    stalkObjHom X hX p φ ≫ stalkResidueHom X hX p η = stalkResidueHom X hX p ξ := by
  apply stalkFlatAlgebraHom_ext
  · exact congrArg (fun f ↦ f.baseHom) (Over.w φ)
  · change ((eqToHom _ ≫ φ.left.schemeHom.stalkMap (η.hom.schemeHom p)) ≫
      η.hom.schemeHom.stalkMap p).hom = (ξ.hom.schemeHom.stalkMap p).hom
    apply congrArg CommRingCat.Hom.hom
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp]
    exact (stalkMap_eqToHom ξ.hom.schemeHom
      (η.hom.schemeHom ≫ φ.left.schemeHom)
      (congrArg (fun f ↦ f.schemeHom) (Over.w φ)).symm p).symm

/-- Taking stalks preserves the identity deformation arrow. -/
theorem stalkObjHom_id (ξ : deformationCategory Λ k X hX) :
    stalkObjHom X hX p (𝟙 ξ) = 𝟙 (stalkObj X hX p ξ) := by
  apply stalkFlatAlgebraHom_ext
  · rfl
  · change (eqToHom _ ≫ (𝟙 ξ.left.scheme : ξ.left.scheme ⟶ ξ.left.scheme).stalkMap _).hom = RingHom.id _
    simp

/-- Taking stalks preserves composition of deformation arrows. -/
theorem stalkObjHom_comp {ξ η ζ : deformationCategory Λ k X hX}
    (φ : ξ ⟶ η) (ψ : η ⟶ ζ) :
    stalkObjHom X hX p (φ ≫ ψ) = stalkObjHom X hX p φ ≫ stalkObjHom X hX p ψ := by
  apply stalkFlatAlgebraHom_ext
  · rfl
  · change (eqToHom _ ≫ (ψ.left.schemeHom ≫ φ.left.schemeHom : ζ.left.scheme ⟶ ξ.left.scheme).stalkMap
      (ζ.hom.schemeHom p)).hom =
      ((eqToHom _ ≫ φ.left.schemeHom.stalkMap (η.hom.schemeHom p)) ≫
      (eqToHom _ ≫ ψ.left.schemeHom.stalkMap (ζ.hom.schemeHom p))).hom
    apply congrArg CommRingCat.Hom.hom
    exact stalkMap_comp_transport φ.left.schemeHom ψ.left.schemeHom
      (ζ.hom.schemeHom p) (η.hom.schemeHom p) (ξ.hom.schemeHom p)
      (congrArg (fun f ↦ f.schemeHom p) (Over.w ψ)).symm
      (congrArg (fun f ↦ f.schemeHom p) (Over.w φ)).symm

variable (Λ k) in
/-- The functor `Def_X ⥤ Def_{O_{X, p}}` sending a deformation `(A, Y)` of `X`
to the stalk pair `(A, O_{Y, schemeHom p})` over `O_{X, p}`. -/
def stalkFunctor :
    deformationCategory Λ k X hX ⥤ stalkDeformationCategory X hX p where
  obj ξ := Over.mk (stalkResidueHom X hX p ξ)
  map φ := Over.homMk (stalkObjHom X hX p φ) (stalkResidueHom_naturality X hX p φ)
  map_id ξ := by
    apply Over.OverMorphism.ext
    exact stalkObjHom_id X hX p ξ
  map_comp φ ψ := by
    apply Over.OverMorphism.ext
    exact stalkObjHom_comp X hX p φ ψ

/-- Objects of `stalkFunctor` are the stalk residue arrows `stalkResidueHom`. -/
theorem stalkFunctor_obj (ξ : deformationCategory Λ k X hX) :
    (stalkFunctor Λ k X hX p).obj ξ = Over.mk (stalkResidueHom X hX p ξ) :=
  rfl

/-- The underlying flat algebra of a stalk-functor image is the stalk pair of the deformation. -/
theorem stalkFunctor_obj_left (ξ : deformationCategory Λ k X hX) :
    ((stalkFunctor Λ k X hX p).obj ξ).left = stalkObj X hX p ξ :=
  rfl

/-- An object of `Def_X` and its stalk image have the same Artinian base. -/
theorem stalkFunctor_obj_left_base (ξ : deformationCategory Λ k X hX) :
    ((stalkFunctor Λ k X hX p).obj ξ).left.base = ξ.left.base :=
  rfl

/-- The algebra of a `stalkFunctor` image is the structure-sheaf stalk at the
preimage of `p`. -/
theorem stalkFunctor_obj_algebra (ξ : deformationCategory Λ k X hX) :
    ((stalkFunctor Λ k X hX p).obj ξ).left.algebra =
      (ξ.left.scheme.presheaf.stalk (ξ.hom.schemeHom p) : Type u) :=
  rfl

/-- `stalkFunctor` lies strictly over `ArtinianLocalAlgCat`. -/
theorem stalkFunctor_comp_forget :
    stalkFunctor Λ k X hX p ⋙
        Over.forget (Fiber.fiberInclusion.obj (residueStalkObj X hX p)) ⋙
          FlatAlgebraCat.forget =
      Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k :=
  rfl

variable (Λ k) in
/-- The stalk functor as a morphism of categories over `C_Λ`. -/
def stalkBasedFunctor :
    BasedCategory.ofFunctor
        (Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k) ⥤ᵇ
      BasedCategory.ofFunctor
        (Over.forget (Fiber.fiberInclusion.obj (residueStalkObj X hX p)) ⋙
          FlatAlgebraCat.forget) :=
  BasedFunctor.ofFunctor (stalkFunctor Λ k X hX p) (stalkFunctor_comp_forget X hX p)

/-- The underlying ordinary functor of `stalkBasedFunctor` is `stalkFunctor`. -/
theorem stalkBasedFunctor_toFunctor :
    (stalkBasedFunctor Λ k X hX p).toFunctor = stalkFunctor Λ k X hX p :=
  rfl

end FlatSchemeCat

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
variable (p : X)

/-- The structure-sheaf stalk with its algebra structure determined by the structure morphism. -/
def structureStalk : Type u :=
  (fun _ ↦ (X.presheaf.stalk p : Type u)) hX

/-- `structureStalk` is the structure-sheaf stalk at `p`. -/
theorem structureStalk_eq : structureStalk X hX p = X.presheaf.stalk p :=
  rfl

/-- The commutative ring structure on `O_{X, p}`. -/
instance instCommRing_structureStalk : CommRing (structureStalk X hX p) :=
  inferInstanceAs (CommRing (X.presheaf.stalk p))

/-- The structure-sheaf stalk is a local ring. -/
instance instIsLocalRing_structureStalk : IsLocalRing (structureStalk X hX p) :=
  inferInstanceAs (IsLocalRing (X.presheaf.stalk p))

/-- The `k`-algebra structure on `O_{X, p}` induced by the structure morphism
`hX`. -/
instance instAlgebra_k_structureStalk : Algebra k (structureStalk X hX p) :=
  algebra_presheafStalk X hX p

/-- Scalar multiplication of `k` on `O_{X, p}` is the germ of the structure
morphism of `X` over `k`. -/
theorem algebraMap_structureStalk (x : k) :
    algebraMap k (structureStalk X hX p) x =
      ((Scheme.ΓSpecIso (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier)).inv ≫
          hX.appTop ≫ X.presheaf.germ ⊤ p trivial).hom x :=
  rfl

/-- On a locally Noetherian scheme, the structure-sheaf stalk is Noetherian. -/
instance instIsNoetherianRing_structureStalk [IsLocallyNoetherian X] :
    IsNoetherianRing (structureStalk X hX p) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk p))

/-- The completion `O_{X, p}^∧` of the local ring at `p`. -/
abbrev completeStalk : Type u :=
  AdicCompletion (maximalIdeal (structureStalk X hX p)) (structureStalk X hX p)

/-- `completeStalk` is the adic completion of `O_{X, p}` along its maximal ideal. -/
theorem completeStalk_eq :
    completeStalk X hX p =
      AdicCompletion (maximalIdeal (structureStalk X hX p)) (structureStalk X hX p) :=
  rfl

/-- Scalar multiplication of `k` on `O_{X, p}^∧` factors through `O_{X, p}`. -/
theorem algebraMap_completeStalk (x : k) :
    algebraMap k (completeStalk X hX p) x =
      algebraMap (structureStalk X hX p) (completeStalk X hX p)
        (algebraMap k (structureStalk X hX p) x) :=
  IsScalarTower.algebraMap_apply k (structureStalk X hX p) (completeStalk X hX p) x

section Henselization

variable [henselianPairInclusion.IsRightAdjoint]

/-- The henselization `O_{X, p}^h` of the local ring at `p`. -/
abbrev henselStalk : Type u :=
  henselizationRing (pairOfIdeal (maximalIdeal (structureStalk X hX p)))

/-- `henselStalk` is the pair henselization of `(O_{X, p}, m_p)`. -/
theorem henselStalk_eq :
    henselStalk X hX p =
      henselizationRing (pairOfIdeal (maximalIdeal (structureStalk X hX p))) :=
  rfl

/-- The `k`-algebra structure on `O_{X, p}^h` via `k → O_{X, p} → O_{X, p}^h`. -/
instance instAlgebra_k_henselStalk : Algebra k (henselStalk X hX p) :=
  (RingHom.comp (toHenselization (pairOfIdeal (maximalIdeal (structureStalk X hX p))))
    (algebraMap k (structureStalk X hX p))).toAlgebra

/-- Scalar multiplication of `k` on `O_{X, p}^h` factors through `O_{X, p}`. -/
theorem algebraMap_henselStalk (x : k) :
    algebraMap k (henselStalk X hX p) x =
      algebraMap (structureStalk X hX p) (henselStalk X hX p)
        (algebraMap k (structureStalk X hX p) x) :=
  rfl

/-- Pair henselization of a Noetherian local stalk remains Noetherian. -/
instance instIsNoetherianRing_henselStalk [IsNoetherianRing (structureStalk X hX p)] :
    IsNoetherianRing (henselStalk X hX p) :=
  @henselizationRing_isNoetherian (pairOfIdeal (maximalIdeal (structureStalk X hX p)))
    (inferInstanceAs (IsNoetherianRing (structureStalk X hX p))) _

end Henselization

variable [AlgebraicGeometry.Flat hX]

/-- The pair `(A, O_{Y, schemeHom p})` attached to a deformation `(A, Y)` of `X`,
as a flat algebra over `A` with residue ring `structureStalk`. -/
def stalkAlgebraObj (ξ : deformationCategory Λ k X hX) : FlatAlgebraCat Λ k :=
  FlatAlgebraCat.of ξ.left.base
    (ξ.left.scheme.presheaf.stalk (ξ.hom.schemeHom p) : Type u)
    (isAlgebra := instAlgebra_structureStalk ξ.left (ξ.hom.schemeHom p))
    (isFlat := stalkObj_flat X hX p ξ)

/-- `stalkAlgebraObj` keeps the Artinian local base of the original deformation. -/
theorem stalkAlgebraObj_base (ξ : deformationCategory Λ k X hX) :
    (stalkAlgebraObj X hX p ξ).base = ξ.left.base :=
  rfl

/-- The residue arrow `(A, O_{Y, schemeHom p}) ⟶ (k, O_{X, p})` induced by
`schemeHom.stalkMap` at `p`, targeting `ofResidue` of `structureStalk`. -/
def stalkAlgebraResidueHom (ξ : deformationCategory Λ k X hX) :
    stalkAlgebraObj X hX p ξ ⟶ FlatAlgebraCat.ofResidue Λ k (structureStalk X hX p) :=
  FlatAlgebraCat.Hom.of ξ.hom.baseHom (ξ.hom.schemeHom.stalkMap p).hom
    (stalkResidueHom_commutes X hX p ξ) (stalkResidueHom_isIso_tensor X hX p ξ)

/-- `stalkAlgebraResidueHom` keeps the underlying morphism of Artinian local
algebras. -/
theorem stalkAlgebraResidueHom_baseHom (ξ : deformationCategory Λ k X hX) :
    (stalkAlgebraResidueHom X hX p ξ).baseHom = ξ.hom.baseHom :=
  rfl

/-- A morphism of deformations of `X` induces the corresponding stalk map of
structure sheaves at the preimage of `p`. -/
def stalkAlgebraObjHom {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    stalkAlgebraObj X hX p ξ ⟶ stalkAlgebraObj X hX p η :=
  FlatAlgebraCat.Hom.of φ.left.baseHom
    (eqToHom
          (congrArg (fun x ↦ ξ.left.scheme.presheaf.stalk x)
            (congrArg (fun h ↦ h.schemeHom p) (Over.w φ)).symm) ≫
        φ.left.schemeHom.stalkMap (η.hom.schemeHom p)).hom
    (stalkObjHom_commutes X hX p φ) (stalkObjHom_isIso_tensor X hX p φ)

/-- `stalkAlgebraObjHom` keeps the underlying morphism of Artinian local algebras. -/
theorem stalkAlgebraObjHom_baseHom {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    (stalkAlgebraObjHom X hX p φ).baseHom = φ.left.baseHom :=
  rfl

variable (Λ k) in
/-- The functor `Def_X ⥤ Def_{O_{X, p}}` sending a deformation `(A, Y)` of `X`
to the stalk pair `(A, O_{Y, schemeHom p})` over `structureStalk`. -/
def stalkAlgebraFunctor :
    deformationCategory Λ k X hX ⥤
      FlatAlgebraCat.deformationCategory Λ k (structureStalk X hX p) where
  obj ξ := Over.mk (stalkAlgebraResidueHom X hX p ξ)
  map φ := Over.homMk (stalkAlgebraObjHom X hX p φ) (stalkResidueHom_naturality X hX p φ)
  map_id ξ := by
    apply Over.OverMorphism.ext
    exact stalkObjHom_id X hX p ξ
  map_comp φ ψ := by
    apply Over.OverMorphism.ext
    exact stalkObjHom_comp X hX p φ ψ

/-- Objects of `stalkAlgebraFunctor` are the residue arrows `stalkAlgebraResidueHom`. -/
theorem stalkAlgebraFunctor_obj (ξ : deformationCategory Λ k X hX) :
    (stalkAlgebraFunctor Λ k X hX p).obj ξ = Over.mk (stalkAlgebraResidueHom X hX p ξ) :=
  rfl

/-- `stalkAlgebraFunctor` lies strictly over `ArtinianLocalAlgCat`. -/
theorem stalkAlgebraFunctor_comp_forget :
    stalkAlgebraFunctor Λ k X hX p ⋙
        FlatAlgebraCat.deformationForget Λ k (structureStalk X hX p) =
      Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k :=
  stalkFunctor_comp_forget X hX p

variable (Λ k) in
/-- The stalk functor as a morphism of categories over `C_Λ`, landing in
`Def_{structureStalk}`. -/
def stalkAlgebraBasedFunctor :
    BasedCategory.ofFunctor
        (Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k) ⥤ᵇ
      BasedCategory.ofFunctor
        (FlatAlgebraCat.deformationForget Λ k (structureStalk X hX p)) :=
  BasedFunctor.ofFunctor (stalkAlgebraFunctor Λ k X hX p)
    (stalkAlgebraFunctor_comp_forget X hX p)

/-- The underlying ordinary functor of `stalkAlgebraBasedFunctor` is
`stalkAlgebraFunctor`. -/
theorem stalkAlgebraBasedFunctor_toFunctor :
    (stalkAlgebraBasedFunctor Λ k X hX p).toFunctor = stalkAlgebraFunctor Λ k X hX p :=
  rfl

/-- `stalkAlgebraBasedFunctor` lies over the scheme-level slice projection. -/
theorem stalkAlgebraBasedFunctor_w :
    (stalkAlgebraBasedFunctor Λ k X hX p).toFunctor ⋙
        FlatAlgebraCat.deformationForget Λ k (structureStalk X hX p) =
      Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k :=
  (stalkAlgebraBasedFunctor Λ k X hX p).w

/-- Taking stalks of a deformation does not change the Artinian local base. -/
theorem stalkAlgebraBasedFunctor_obj_base (ξ : deformationCategory Λ k X hX) :
    ((stalkAlgebraBasedFunctor Λ k X hX p).toFunctor.obj ξ).left.base = ξ.left.base :=
  rfl

end FlatSchemeCat

end
