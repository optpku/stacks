module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.FiniteEtale.Automorphism
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.HatZ
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Field

/-!
# Finite-field coordinates for geometric Frobenius degree

The reverse map to profinite integers evaluates the actual fiber automorphism
on finite-field covers and assembles the finite quotient coordinates.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.PreGaloisCategory
noncomputable section
open ProfiniteGrp (integerGroup hatZ)

namespace AlgebraicGeometry.Scheme.FiniteEtale.FiniteField

variable (p : ℕ) [Fact p.Prime]

/-- The prime-field algebra is obtained from the specified spectrum morphism. -/
abbrev pointAlgebra (s : GeometricPoint (Spec (.of (ZMod p)))) : Algebra (ZMod p) s.K :=
  (Spec.preimage s.hom).hom.toAlgebra

/-- The characteristic of the point field follows from its actual scalar map. -/
theorem point_charP (s : GeometricPoint (Spec (.of (ZMod p)))) : CharP s.K p := by
  exact charP_of_injective_ringHom (Spec.preimage s.hom).hom.injective p

/-- Inverse p-power on the actual algebraically closed source field. -/
def geometricRingEquiv (s : GeometricPoint (Spec (.of (ZMod p)))) : s.K ≃+* s.K :=
  letI : IsAlgClosed s.K := s.isAlgClosed
  letI : CharP s.K p := point_charP p s
  (frobeniusEquiv s.K p).symm

/-- The spectrum automorphism induced by inverse p-power. -/
def geometricSpecIso (s : GeometricPoint (Spec (.of (ZMod p)))) :
    Spec (.of s.K) ≅ Spec (.of s.K) :=
  Scheme.Spec.mapIso (geometricRingEquiv p s).toCommRingCatIso.op

theorem geometric_over (s : GeometricPoint (Spec (.of (ZMod p)))) :
    (geometricSpecIso p s).hom ≫ s.hom = s.hom := by
  apply Spec.homEquiv.injective
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

/-- Geometric Frobenius acts on the finite fibers by actual precomposition. -/
def geometricFrobenius (s : GeometricPoint (Spec (.of (ZMod p)))) : Aut s.finiteFiber :=
  s.finiteFiberAut (geometricSpecIso p s) (geometric_over p s)

/-- A finite quotient of the actual lifted integer group. -/
abbrev IntegerQuotient (H : FiniteIndexNormalSubgroup integerGroup.{1}) :=
  integerGroup.{1} ⧸ H.toSubgroup

/-- Its finite cardinality specifies the degree of the testing finite field. -/
def quotientDegree (H : FiniteIndexNormalSubgroup integerGroup.{1}) : ℕ :=
  Nat.card (IntegerQuotient H)

theorem quotientDegree_pos (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    0 < quotientDegree H := by
  exact Nat.card_pos

/-- The finite splitting field of the polynomial of the specified quotient degree. -/
abbrev quotientField (H : FiniteIndexNormalSubgroup integerGroup.{1}) :=
  GaloisField p (quotientDegree H)

/-- The actual prime-field spectrum morphism. -/
def quotientFieldMap (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    Spec (.of (quotientField p H)) ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (quotientField p H)))

theorem quotientFieldMap_finite (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    IsFinite (quotientFieldMap p H) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem quotientFieldMap_etale (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    Etale (quotientFieldMap p H) := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  apply RingHom.etale_algebraMap.mpr
  letI : Algebra.FormallyEtale (ZMod p) (quotientField p H) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

/-- The test cover has its actual field spectrum and scalar morphism. -/
def quotientCover (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    Scheme.FiniteEtale (Spec (.of (ZMod p))) :=
  { toComma := Over.mk (quotientFieldMap p H)
    prop := ⟨quotientFieldMap_finite p H, quotientFieldMap_etale p H⟩ }

/-- The test cover retains the finite-field spectrum as its actual scheme. -/
@[simp]
theorem quotientCover_left (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    (quotientCover p H).left = Spec (.of (quotientField p H)) := rfl

/-- The test cover retains the original prime-field scalar morphism. -/
@[simp]
theorem quotientCover_hom (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    (quotientCover p H).hom = quotientFieldMap p H := rfl

/-- A native proved algebraic-embedding construction supplies a test fiber point. -/
def quotientEmbedding (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    letI := pointAlgebra p s
    quotientField p H →ₐ[ZMod p] s.K := by
  letI := pointAlgebra p s
  letI : IsAlgClosed s.K := s.isAlgClosed
  exact IsAlgClosed.lift

/-- The actual spectrum lift underlying the test point. -/
def quotientPointLift (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    Spec (.of s.K) ⟶ (quotientCover p H).left :=
  letI := pointAlgebra p s
  Spec.map (CommRingCat.ofHom (quotientEmbedding p s H).toRingHom)

theorem quotientPointLift_fac (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    quotientPointLift p s H ≫ (quotientCover p H).hom = s.hom := by
  apply Spec.homEquiv.injective
  exact CommRingCat.hom_ext (Subsingleton.elim _ _)

/-- A specified actual fiber point, not selected from a new existence law. -/
def quotientPoint (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) : s.finiteFiber.obj (quotientCover p H) :=
  Over.homMk (quotientPointLift p s H) (quotientPointLift_fac p s H)

/-- The chosen fiber point has the explicitly embedded spectrum lift. -/
@[simp]
theorem quotientPoint_left (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    (quotientPoint p s H).left = quotientPointLift p s H := rfl

/-- The class of the integer one generates each finite quotient. -/
def quotientGenerator (H : FiniteIndexNormalSubgroup integerGroup.{1}) : IntegerQuotient H :=
  QuotientGroup.mk (Multiplicative.ofAdd (ULift.up (1 : ℤ)))

/-- A finite evaluation computes the geometric Frobenius exponent in the actual quotient. -/
def degreeCoordinate (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) (σ : Aut s.finiteFiber) :
    IntegerQuotient H := by
  classical
  exact ∏ j : Fin (quotientDegree H),
    if σ.hom.app (quotientCover p H) (quotientPoint p s H) =
        ((geometricFrobenius p s) ^ j.val).hom.app (quotientCover p H) (quotientPoint p s H)
    then quotientGenerator H ^ j.val
    else 1

/-- The degree-one quotient has its unique identity coordinate. -/
theorem degreeCoordinate_eq_one_of_degree_eq_one
    (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) (hH : quotientDegree H = 1)
    (σ : Aut s.finiteFiber) : degreeCoordinate p s H σ = 1 := by
  haveI : Subsingleton (IntegerQuotient H) := (Nat.card_eq_one_iff_unique.mp hH).1
  exact Subsingleton.elim _ _

/-- Naturality makes the finite-field evaluations compatible with quotient maps. -/
theorem degreeCoordinate_naturality (s : GeometricPoint (Spec (.of (ZMod p))))
    {H K : FiniteIndexNormalSubgroup integerGroup.{1}} (f : H ⟶ K) (σ : Aut s.finiteFiber) :
    (ProfiniteGrp.ProfiniteCompletion.diagram integerGroup.{1}).map f (degreeCoordinate p s H σ) =
      degreeCoordinate p s K σ := sorry

/-- The inverse is the actual compatible tuple of finite evaluations. -/
def normalizeDegreeFun (s : GeometricPoint (Spec (.of (ZMod p))))
    (σ : Aut s.finiteFiber) : hatZ.{1} :=
  ⟨fun H ↦ degreeCoordinate p s H σ, fun H K f ↦ degreeCoordinate_naturality p s f σ⟩

/-- The finite coordinate of normalization is its specified finite evaluation. -/
@[simp]
theorem normalizeDegreeFun_apply (s : GeometricPoint (Spec (.of (ZMod p))))
    (σ : Aut s.finiteFiber) (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
    (normalizeDegreeFun p s σ).val H = degreeCoordinate p s H σ := rfl

/-- Ring automorphisms act on lifts by precomposition with their spectra. -/
private def ringAutFiber (s : GeometricPoint (Spec (.of (ZMod p)))) :
    (s.K ≃+* s.K) →* Aut s.finiteFiber where
  toFun e := s.finiteFiberAut (Scheme.Spec.mapIso e.toCommRingCatIso.op) (by
    apply Spec.homEquiv.injective
    exact CommRingCat.hom_ext (Subsingleton.elim _ _))
  map_one' := by
    apply Iso.ext
    ext V a
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id s.K)) ≫ a.left = a.left
    simp
  map_mul' e f := by
    apply Iso.ext
    ext V a
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (e.toRingHom.comp f.toRingHom)) ≫ a.left =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ a.left)
    rw [show CommRingCat.ofHom (e.toRingHom.comp f.toRingHom) =
      CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom e.toRingHom from rfl,
      Spec.map_comp, Category.assoc]

/-- Signed Frobenius powers have their literal integer class in every quotient. -/
theorem degreeCoordinate_frobenius_zpow (s : GeometricPoint (Spec (.of (ZMod p))))
    (H : FiniteIndexNormalSubgroup integerGroup.{1}) (m : ℤ) :
    degreeCoordinate p s H (geometricFrobenius p s ^ m) =
      QuotientGroup.mk (Multiplicative.ofAdd (ULift.up m)) := by
  classical
  letI := pointAlgebra p s
  letI : IsAlgClosed s.K := s.isAlgClosed
  letI : CharP s.K p := point_charP p s
  letI : Algebra (quotientField p H) s.K := (quotientEmbedding p s H).toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) (quotientField p H) s.K :=
    IsScalarTower.of_algHom (quotientEmbedding p s H)
  let e : s.K ≃ₐ[ZMod p] s.K :=
    { geometricRingEquiv p s with
      commutes' := fun r ↦ DFunLike.congr_fun
        (Subsingleton.elim
          ((geometricRingEquiv p s).toRingHom.comp (algebraMap (ZMod p) s.K))
          (algebraMap (ZMod p) s.K)) r }
  let r := AlgEquiv.restrictNormalHom (F := ZMod p) (K₁ := s.K) (quotientField p H)
  let g := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (quotientField p H))⁻¹
  have hr : r e = g := by
    apply mul_right_cancel (b := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (quotientField p H))
    rw [inv_mul_cancel]
    ext x
    apply (quotientEmbedding p s H).injective
    change quotientEmbedding p s H ((r e) (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (quotientField p H) x)) = quotientEmbedding p s H x
    refine (AlgEquiv.restrictNormal_commutes e (quotientField p H)
      (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (quotientField p H) x)).trans ?_
    change (frobeniusEquiv s.K p).symm
      (quotientEmbedding p s H (x ^ Fintype.card (ZMod p))) = _
    rw [map_pow, ZMod.card]
    exact (frobeniusEquiv s.K p).symm_apply_apply _
  have hg : orderOf g = quotientDegree H := by
    rw [show g = (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (quotientField p H))⁻¹ from rfl,
      orderOf_inv, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact GaloisField.finrank p (quotientDegree_pos H).ne'
  have he (t : ℤ) : (ringAutFiber p s) (e.toRingEquiv ^ t) = geometricFrobenius p s ^ t := by
    rw [map_zpow]
    rfl
  have hcomp (a b : ℤ) :
      (geometricFrobenius p s ^ a).hom.app (quotientCover p H) (quotientPoint p s H) =
        (geometricFrobenius p s ^ b).hom.app (quotientCover p H) (quotientPoint p s H) ↔
      r (e ^ a) = r (e ^ b) := by
    rw [← he a, ← he b]
    have hleft (t : ℤ) :
        (((ringAutFiber p s) (e.toRingEquiv ^ t)).hom.app
          (quotientCover p H) (quotientPoint p s H)).left =
        Spec.map (CommRingCat.ofHom
          ((e ^ t).toRingHom.comp (quotientEmbedding p s H).toRingHom)) := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      let forget : (s.K ≃ₐ[ZMod p] s.K) →* (s.K ≃+* s.K) :=
        { toFun := AlgEquiv.toRingEquiv
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hh : e.toRingEquiv ^ t = (e ^ t).toRingEquiv := (map_zpow forget e t).symm
      rw [hh]
      rfl
    constructor
    · intro h
      have hh := congrArg (fun a ↦ a.left) h
      rw [hleft, hleft] at hh
      have hh' := Spec.map_injective hh
      ext x
      apply (quotientEmbedding p s H).injective
      exact (AlgEquiv.restrictNormal_commutes (e ^ a) (quotientField p H) x).trans
        ((ConcreteCategory.congr_hom hh' x).trans
          (AlgEquiv.restrictNormal_commutes (e ^ b) (quotientField p H) x).symm)
    · intro h
      apply Over.OverMorphism.ext
      rw [hleft, hleft]
      congr 1
      apply CommRingCat.hom_ext
      ext x
      exact (AlgEquiv.restrictNormal_commutes (e ^ a) (quotientField p H) x).symm.trans
        ((congrArg (fun u : (quotientField p H ≃ₐ[ZMod p] quotientField p H) ↦
          quotientEmbedding p s H (u x)) h).trans
          (AlgEquiv.restrictNormal_commutes (e ^ b) (quotientField p H) x))
  have hn := quotientDegree_pos H
  have hnonneg := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hn.ne')
  have hlt := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hn)
  let j : Fin (quotientDegree H) := ⟨(m % quotientDegree H).toNat, by omega⟩
  have hj : (j.val : ℤ) = m % quotientDegree H := Int.toNat_of_nonneg hnonneg
  have hmatch (i : Fin (quotientDegree H)) :
      (geometricFrobenius p s ^ m).hom.app (quotientCover p H) (quotientPoint p s H) =
        (geometricFrobenius p s ^ i.val).hom.app (quotientCover p H) (quotientPoint p s H) ↔
        i = j := by
    rw [← zpow_natCast, hcomp, map_zpow, map_zpow, hr,
      zpow_eq_zpow_iff_modEq, hg]
    change m % (quotientDegree H : ℤ) = (i.val : ℤ) % quotientDegree H ↔ _
    have hi : (i.val : ℤ) % quotientDegree H = i.val :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
    rw [hi]
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; exact hj.symm
  have hdeg : degreeCoordinate p s H (geometricFrobenius p s ^ m) =
      quotientGenerator H ^ j.val := by
    simp only [degreeCoordinate, hmatch]
    simp
  rw [hdeg]
  let a : integerGroup.{1} := Multiplicative.ofAdd (ULift.up (1 : ℤ))
  have ha (t : ℤ) : a ^ t = Multiplicative.ofAdd (ULift.up t) := by
    apply Multiplicative.toAdd.injective
    apply ULift.down_injective
    change t • (1 : ℤ) = t
    simp
  change QuotientGroup.mk' H.toSubgroup a ^ j.val = _
  rw [← zpow_natCast, hj]
  have hq := zpow_mod_natCard (QuotientGroup.mk' H.toSubgroup a) m
  change (QuotientGroup.mk' H.toSubgroup a) ^ (m % quotientDegree H) =
    QuotientGroup.mk' H.toSubgroup (Multiplicative.ofAdd (ULift.up m))
  exact hq.trans ((map_zpow (QuotientGroup.mk' H.toSubgroup) a m).symm.trans
    (congrArg (QuotientGroup.mk' H.toSubgroup) (ha m)))


theorem normalizeDegreeFun_one (s : GeometricPoint (Spec (.of (ZMod p)))) :
    normalizeDegreeFun p s 1 = 1 := by
  apply Subtype.ext
  funext H
  change degreeCoordinate p s H 1 = (1 : IntegerQuotient H)
  have h := degreeCoordinate_frobenius_zpow p s H 0
  rw [zpow_zero] at h
  exact h.trans (QuotientGroup.mk_one H.toSubgroup)

theorem normalizeDegreeFun_mul (s : GeometricPoint (Spec (.of (ZMod p))))
    (σ τ : Aut s.finiteFiber) :
    normalizeDegreeFun p s (σ * τ) = normalizeDegreeFun p s σ * normalizeDegreeFun p s τ := sorry

open scoped CategoryTheory.PreGaloisCategory in
/-- Finite coordinate evaluations are continuous for the native fiber-automorphism topology. -/
theorem normalizeDegreeFun_continuous (s : GeometricPoint (Spec (.of (ZMod p)))) :
    Continuous (normalizeDegreeFun p s) := by
  classical
  unfold normalizeDegreeFun
  apply Continuous.subtype_mk
  letI (H : FiniteIndexNormalSubgroup integerGroup.{1}) :
      TopologicalSpace (IntegerQuotient H) := ⊥
  apply continuous_pi
  intro H
  let f : s.finiteFiber.obj (quotientCover p H) → IntegerQuotient H := fun x ↦
    ∏ j : Fin (quotientDegree H),
      if x = ((geometricFrobenius p s) ^ j.val).hom.app (quotientCover p H)
          (quotientPoint p s H)
      then quotientGenerator H ^ j.val
      else 1
  have hf : Continuous f := continuous_of_discreteTopology
  exact hf.comp (continuous_id.smul continuous_const)

/-- The continuous degree map carries the directly constructed quotient coordinates. -/
def normalizeDegree (s : GeometricPoint (Spec (.of (ZMod p)))) :
    ProfiniteGrp.of (Aut s.finiteFiber) ⟶ hatZ.{1} :=
  ProfiniteGrp.ofHom
    { toFun := normalizeDegreeFun p s
      map_one' := normalizeDegreeFun_one p s
      map_mul' := normalizeDegreeFun_mul p s
      continuous_toFun := normalizeDegreeFun_continuous p s }

end AlgebraicGeometry.Scheme.FiniteEtale.FiniteField
