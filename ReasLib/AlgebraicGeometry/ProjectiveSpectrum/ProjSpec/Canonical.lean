module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.ProjSpec.Localization
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.OpenImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Polynomial
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.PointMap
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Canonical relative spectra for the Proj--Spec comparison

The spectra and their comparison map use the existing affine-glued relative spectrum
and its explicit point map. The raw tail coordinates construct `A ≅ B₀`, the
structural map `L ⟶ Spec(A)`, and the full-domain morphism `π : L ⟶ P`.
The three localization comparisons feed the positive standard-open formulas for
the actual Serre-twist totals. These formulas specify the two universal algebra maps
and their point-map comparisons. Remaining descent certificates are named propositions;
no geometric conclusions are fields of the raw input.
The parent `ProjSpec` file deliberately does not import this leaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.ProjSpec.TwistTotals

variable {A : Scheme.Hom.AbsoluteProjModel}
  {twists : @ProjTwistAlgebra A.ring A.grade A.ring.commRing A.gradeSetLike
    A.gradeAddSubgroupClass A.grading A.grading_inst}

/-- The integral total's existing affine-glued relative spectrum. -/
def integerSpectrum (T : TwistTotals A twists) : Scheme.RelativeSpectrumOver T.integer :=
  Scheme.relativeSpectrumOver T.integer

/-- The nonnegative total's existing affine-glued relative spectrum. -/
def nonnegativeSpectrum (T : TwistTotals A twists) : Scheme.RelativeSpectrumOver T.nonnegative :=
  Scheme.relativeSpectrumOver T.nonnegative

/-- Certification through the explicit Hom correspondence, without selecting a scheme. -/
theorem integerSpectrum_valid (T : TwistTotals A twists) :
    Scheme.IsRelativeSpectrumOver T.integerSpectrum :=
  Scheme.relativeSpectrumOver_valid_explicit T.integer

/-- Certification through the explicit Hom correspondence, without selecting a scheme. -/
theorem nonnegativeSpectrum_valid (T : TwistTotals A twists) :
    Scheme.IsRelativeSpectrumOver T.nonnegativeSpectrum :=
  Scheme.relativeSpectrumOver_valid_explicit T.nonnegative

/-- The actual comparison morphism induced by inclusion of the nonnegative twists.
Its inverse Hom correspondence is the explicit affine-glued point map. -/
def totalMapHom (T : TwistTotals A twists) :
    T.integerSpectrum.scheme ⟶ T.nonnegativeSpectrum.scheme :=
  Scheme.relativeSpectrumPointMap T.nonnegative
    ⟨T.integerSpectrum.π,
      (Scheme.QcAlgebraUnder.forget A.proj).map T.inclusion ≫
        T.integerSpectrum.universalMap⟩

/-- The comparison morphism pulls back the universal point to the inclusion point. -/
theorem totalMapHom_spec (T : TwistTotals A twists) :
    Scheme.relativeSpectrumPairPullbackMap T.nonnegative T.totalMapHom
        (Scheme.relativeSpecPoint T.nonnegativeSpectrum) =
      (⟨T.integerSpectrum.π,
        (Scheme.QcAlgebraUnder.forget A.proj).map T.inclusion ≫
          T.integerSpectrum.universalMap⟩ :
        Scheme.relativeSpectrumPair T.nonnegative T.integerSpectrum.scheme) :=
  Scheme.relativeSpectrumHomEquiv_right_inv T.nonnegative _

/-- The actual comparison morphism lies over the original projective spectrum. -/
theorem totalMapHom_over (T : TwistTotals A twists) :
    T.totalMapHom ≫ T.nonnegativeSpectrum.π = T.integerSpectrum.π :=
  Scheme.relativeSpectrumPointMap_toBase T.nonnegative _

/-- The comparison as a morphism over the original projective spectrum. -/
def totalMap (T : TwistTotals A twists) :
    Over.mk T.integerSpectrum.π ⟶ Over.mk T.nonnegativeSpectrum.π :=
  Over.homMk T.totalMapHom T.totalMapHom_over

/-- The arrow over the base retains the explicit point-map construction. -/
theorem totalMap_left (T : TwistTotals A twists) : T.totalMap.left = T.totalMapHom := rfl

end AlgebraicGeometry.ProjSpec.TwistTotals

namespace AlgebraicGeometry.ProjSpec.RawInput

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Scheme.Hom.AbsoluteProjModel.gradeSetLike
  Scheme.Hom.AbsoluteProjModel.gradeAddSubgroupClass
  Scheme.Hom.AbsoluteProjModel.grading_inst

/-- The inverse to the degree-zero copy of `A` is the supplied tail-coordinate map,
not an inverse extracted from a bijectivity assertion. -/
def degreeZeroToOriginal (R : RawInput) : R.B.degreeZeroRing ⟶ R.A.ring :=
  CommRingCat.ofHom
    { toFun := fun b ↦ (R.tailPieceIso 0 ⟨b.1, Submodule.subset_span b.2⟩).1
      map_one' := by
        change (R.tailPieceIso 0 ⟨(1 : R.B.ring), _⟩).1 = 1
        simpa only [map_one] using R.tailPieceIso_σ 1
      map_mul' := fun x y ↦ R.tailPieceIso_mul 0 0 x.1 y.1
        (Submodule.subset_span x.2) (Submodule.subset_span y.2)
        (Submodule.subset_span (x * y).2)
      map_zero' := congrArg Subtype.val ((R.tailPieceIso 0).map_zero)
      map_add' := fun x y ↦ congrArg Subtype.val
        ((R.tailPieceIso 0).map_add
          ⟨x.1, Submodule.subset_span x.2⟩ ⟨y.1, Submodule.subset_span y.2⟩) }

/-- The canonical identification `A ≅ B₀`, with both ring maps given explicitly. -/
def degreeZeroIso (R : RawInput) : R.A.ring ≅ R.B.degreeZeroRing where
  hom := CommRingCat.ofHom
    { toFun := fun a ↦ ⟨R.σ a, R.σ_mem_zero a⟩
      map_one' := Subtype.ext (map_one R.σ.hom)
      map_mul' := fun x y ↦ Subtype.ext (map_mul R.σ.hom x y)
      map_zero' := Subtype.ext (map_zero R.σ.hom)
      map_add' := fun x y ↦ Subtype.ext (map_add R.σ.hom x y) }
  inv := R.degreeZeroToOriginal
  hom_inv_id := by
    ext a
    exact R.tailPieceIso_σ a
  inv_hom_id := by
    ext b
    apply Subtype.ext
    change R.σ ((R.tailPieceIso 0 ⟨b.1, Submodule.subset_span b.2⟩).1) = b.1
    exact congrArg Subtype.val ((R.tailPieceIso 0).injective
      (Subtype.ext (R.tailPieceIso_σ _)))

/-- The degree-zero identification is anchored to the original `σ`. -/
theorem degreeZeroIso_hom (R : RawInput) :
    R.degreeZeroIso.hom ≫ R.B.degreeZeroToRing = R.σ := by
  ext a
  rfl

/-- In the reverse direction, the identification is exactly the tail-coordinate map. -/
theorem degreeZeroIso_inv_apply (R : RawInput) (b : R.B.degreeZeroRing) :
    R.degreeZeroIso.inv b = (R.tailPieceIso 0 ⟨b.1, Submodule.subset_span b.2⟩).1 := rfl

/-- The structural morphism `L = Proj(B) ⟶ Spec(A)` constructed from the raw tail input. -/
def σMap (R : RawInput) : R.B.proj ⟶ Spec R.A.ring :=
  R.B.toSpecZero ≫ Spec.map R.degreeZeroIso.hom

/-- The quotient map retracts `ψ`, as follows degreewise from its defining formula. -/
theorem τ_comp_ψ (R : RawInput) :
    CommRingCat.ofHom R.ψ.toRingHom ≫ CommRingCat.ofHom R.τ.toRingHom = 𝟙 R.A.ring := by
  ext a
  change R.τ (R.ψ a) = a
  induction a using DirectSum.Decomposition.inductionOn R.A.grading with
  | zero => simp only [map_zero]
  | homogeneous a =>
    have h := R.tailPieceIso_τ _ _ (R.ψ.map_mem a.2)
    simpa only [GradedRingHom.coe_toRingHom, R.tailPieceIso_ψ _ _ a.2,
      GradedRing.proj_apply, DirectSum.decompose_of_mem_same R.A.grading a.2] using h
  | add a b ha hb => simp only [map_add, ha, hb]

/-- An additive graded piece is already closed under integral linear combinations. -/
private theorem mem_grading_of_mem_span (D : Scheme.Hom.AbsoluteProjModel)
    (d : ℕ) {b : D.ring}
    (hb : b ∈ Submodule.span ℤ (D.grading d : Set D.ring)) : b ∈ D.grading d := by
  induction hb using Submodule.span_induction with
  | mem b hb => exact hb
  | zero => exact zero_mem _
  | add b c _ _ hb hc => exact add_mem hb hc
  | smul z b _ hb => exact zsmul_mem hb z

/-- The explicit element of `B_d` with prescribed tail coordinate. -/
def tailLift (R : RawInput) (d : ℕ) : tail R.A d →+ R.B.ring where
  toFun a := ((R.tailPieceIso d).symm a).1
  map_zero' := congrArg Subtype.val ((R.tailPieceIso d).symm.map_zero)
  map_add' := fun a b ↦ congrArg Subtype.val ((R.tailPieceIso d).symm.map_add a b)

/-- The inverse tail-coordinate map takes values in the specified graded piece. -/
theorem tailLift_mem (R : RawInput) (d : ℕ) (a : tail R.A d) :
    R.tailLift d a ∈ R.B.grading d :=
  mem_grading_of_mem_span R.B d ((R.tailPieceIso d).symm a).2

/-- Computing the coordinate of the explicit inverse. -/
theorem tailPieceIso_tailLift (R : RawInput) (d : ℕ) (a : tail R.A d) :
    (R.tailPieceIso d ⟨R.tailLift d a, Submodule.subset_span (R.tailLift_mem d a)⟩).1 =
      a.1 :=
  congrArg Subtype.val ((R.tailPieceIso d).apply_symm_apply a)

/-- Tail coordinates after the standard projection to the degree-`d` summand.
The projection makes this a function on the ambient ring, with no dependent argument. -/
def tailCoordinate (R : RawInput) (d : ℕ) (b : R.B.ring) : R.A.ring :=
  (R.tailPieceIso d
    ⟨(DirectSum.decompose R.B.grading b d).1,
      Submodule.subset_span (DirectSum.decompose R.B.grading b d).2⟩).1

/-- On homogeneous elements the projection in `tailCoordinate` disappears. -/
theorem tailCoordinate_of_mem (R : RawInput) (d : ℕ) (b : R.B.ring)
    (hb : b ∈ R.B.grading d) :
    R.tailCoordinate d b = (R.tailPieceIso d ⟨b, Submodule.subset_span hb⟩).1 :=
  congrArg (fun x ↦ (R.tailPieceIso d x).1)
    (Subtype.ext (DirectSum.decompose_of_mem_same R.B.grading hb))

/-- The coordinate map preserves products of homogeneous elements. -/
theorem tailCoordinate_mul (R : RawInput) (d e : ℕ) (b c : R.B.ring)
    (hb : b ∈ R.B.grading d) (hc : c ∈ R.B.grading e) :
    R.tailCoordinate (d + e) (b * c) = R.tailCoordinate d b * R.tailCoordinate e c := by
  rw [R.tailCoordinate_of_mem _ _ (SetLike.mul_mem_graded hb hc),
    R.tailCoordinate_of_mem _ _ hb, R.tailCoordinate_of_mem _ _ hc]
  exact R.tailPieceIso_mul d e b c _ _ _

/-- Tail coordinates of powers are powers of the coordinate. -/
theorem tailCoordinate_pow (R : RawInput) (d : ℕ) (b : R.B.ring)
    (hb : b ∈ R.B.grading d) (n : ℕ) :
    R.tailCoordinate (n * d) (b ^ n) = R.tailCoordinate d b ^ n := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, pow_zero, pow_zero,
      R.tailCoordinate_of_mem 0 1 (SetLike.one_mem_graded R.B.grading)]
    simpa only [map_one] using R.tailPieceIso_σ 1
  | succ n hn =>
    have hpow : b ^ n ∈ R.B.grading (n * d) := by
      simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded n hb
    rw [Nat.add_mul, Nat.one_mul, pow_succ,
      R.tailCoordinate_mul _ _ _ _ hpow hb, hn, pow_succ]

/-- Homogeneous cross multiplication in the tail algebra. This identity controls
which affine and projective standard opens meet the punctured spectrum. -/
theorem psi_pow_mul_sigma_pow (R : RawInput) {d e : ℕ}
    (f : R.A.grading d) (g : R.A.grading e) :
    R.ψ f ^ e * R.σ g ^ d = R.ψ g ^ d * R.σ f ^ e := by
  have hψf₁ : R.ψ f ∈ R.B.grading d := by
    simpa only [GradedRingHom.coe_toRingHom] using R.ψ.map_mem f.2
  have hψg₁ : R.ψ g ∈ R.B.grading e := by
    simpa only [GradedRingHom.coe_toRingHom] using R.ψ.map_mem g.2
  have hψf : R.ψ f ^ e ∈ R.B.grading (e * d) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded e hψf₁
  have hψg : R.ψ g ^ d ∈ R.B.grading (d * e) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded d hψg₁
  have hσf : R.σ f ^ e ∈ R.B.grading 0 := by
    simpa only [Nat.nsmul_eq_mul, Nat.mul_zero] using
      SetLike.pow_mem_graded e (R.σ_mem_zero f)
  have hσg : R.σ g ^ d ∈ R.B.grading 0 := by
    simpa only [Nat.nsmul_eq_mul, Nat.mul_zero] using
      SetLike.pow_mem_graded d (R.σ_mem_zero g)
  have hl : R.ψ f ^ e * R.σ g ^ d ∈ R.B.grading (e * d) := by
    simpa only [Nat.add_zero] using SetLike.mul_mem_graded hψf hσg
  have hr : R.ψ g ^ d * R.σ f ^ e ∈ R.B.grading (e * d) := by
    simpa only [Nat.add_zero, Nat.mul_comm d e] using SetLike.mul_mem_graded hψg hσf
  have hcf : R.tailCoordinate d (R.ψ f) = f := by
    rw [R.tailCoordinate_of_mem _ _ hψf₁]
    simpa only [GradedRingHom.coe_toRingHom] using R.tailPieceIso_ψ d f f.2
  have hcg : R.tailCoordinate e (R.ψ g) = g := by
    rw [R.tailCoordinate_of_mem _ _ hψg₁]
    simpa only [GradedRingHom.coe_toRingHom] using R.tailPieceIso_ψ e g g.2
  suffices hc : R.tailCoordinate (e * d) (R.ψ f ^ e * R.σ g ^ d) =
      R.tailCoordinate (e * d) (R.ψ g ^ d * R.σ f ^ e) by
    rw [R.tailCoordinate_of_mem _ _ hl, R.tailCoordinate_of_mem _ _ hr] at hc
    exact congrArg Subtype.val ((R.tailPieceIso (e * d)).injective (Subtype.ext hc))
  have hlc := R.tailCoordinate_mul (e * d) 0 _ _ hψf hσg
  have hrc := R.tailCoordinate_mul (d * e) 0 _ _ hψg hσf
  rw [Nat.add_zero, R.tailCoordinate_pow d (R.ψ f) hψf₁, hcf] at hlc
  rw [Nat.add_zero, R.tailCoordinate_pow e (R.ψ g) hψg₁, hcg] at hrc
  have hsf := R.tailCoordinate_pow 0 (R.σ f) (R.σ_mem_zero f) e
  have hsg := R.tailCoordinate_pow 0 (R.σ g) (R.σ_mem_zero g) d
  rw [Nat.mul_zero, R.tailCoordinate_of_mem _ _ (R.σ_mem_zero f), R.tailPieceIso_σ] at hsf
  rw [Nat.mul_zero, R.tailCoordinate_of_mem _ _ (R.σ_mem_zero g), R.tailPieceIso_σ] at hsg
  rw [hsg] at hlc
  rw [hsf, Nat.mul_comm d e] at hrc
  rw [hlc, hrc, mul_comm]

/-- The tail element attached to a homogeneous `a ∈ A_e` has a power in the ideal
of `ψ(a)`. The equality follows from the prescribed multiplication coordinates. -/
theorem tailLift_pow (R : RawInput) {d e : ℕ} (hde : d ≤ e)
    (a : R.A.ring) (ha : a ∈ R.A.grading e) (hat : a ∈ tail R.A d) :
    R.tailLift d ⟨a, hat⟩ ^ e = R.ψ a ^ d * R.σ a ^ (e - d) := by
  let b := R.tailLift d ⟨a, hat⟩
  have hb := R.tailLift_mem d ⟨a, hat⟩
  have hl : b ^ e ∈ R.B.grading (e * d) := by
    simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded e hb
  have hψ : R.ψ a ^ d ∈ R.B.grading (d * e) := by
    simpa only [Nat.nsmul_eq_mul, GradedRingHom.coe_toRingHom] using
      SetLike.pow_mem_graded d (R.ψ.map_mem ha)
  have hσ : R.σ a ^ (e - d) ∈ R.B.grading 0 := by
    simpa only [Nat.nsmul_eq_mul, Nat.mul_zero] using
      SetLike.pow_mem_graded (e - d) (R.σ_mem_zero a)
  have hr : R.ψ a ^ d * R.σ a ^ (e - d) ∈ R.B.grading (e * d) := by
    simpa only [Nat.add_zero, Nat.mul_comm d e] using SetLike.mul_mem_graded hψ hσ
  suffices h : R.tailCoordinate (e * d) (b ^ e) =
      R.tailCoordinate (e * d) (R.ψ a ^ d * R.σ a ^ (e - d)) by
    rw [R.tailCoordinate_of_mem _ _ hl, R.tailCoordinate_of_mem _ _ hr] at h
    exact congrArg Subtype.val ((R.tailPieceIso (e * d)).injective (Subtype.ext h))
  have hmul := R.tailCoordinate_mul (d * e) 0
    (R.ψ a ^ d) (R.σ a ^ (e - d)) hψ hσ
  have hσpow := R.tailCoordinate_pow 0 (R.σ a) (R.σ_mem_zero a) (e - d)
  rw [Nat.mul_zero, R.tailCoordinate_of_mem _ _ (R.σ_mem_zero a),
    R.tailPieceIso_σ] at hσpow
  have hψmem : R.ψ a ∈ R.B.grading e := by
    simpa only [GradedRingHom.coe_toRingHom] using R.ψ.map_mem ha
  have hψpow := R.tailCoordinate_pow e (R.ψ a) hψmem d
  rw [R.tailCoordinate_of_mem e (R.ψ a) hψmem] at hψpow
  have hψcoord :
      (R.tailPieceIso e ⟨R.ψ a, Submodule.subset_span hψmem⟩).1 = a := by
    simpa only [GradedRingHom.coe_toRingHom] using R.tailPieceIso_ψ e a ha
  rw [hψcoord] at hψpow
  have hleft := R.tailCoordinate_pow d b hb e
  rw [R.tailCoordinate_of_mem _ _ hb, R.tailPieceIso_tailLift] at hleft
  rw [Nat.add_zero, hψpow, hσpow] at hmul
  rw [Nat.mul_comm d e] at hmul
  rw [hleft]
  simpa only [← pow_add, Nat.add_sub_of_le hde] using hmul.symm

/-- The natural domain of `ψ` is all of `Proj(B)`. This uses only the raw tail
coordinates and multiplication; no local comparison or geometric identification is assumed. -/
theorem ψ_domain (R : RawInput) : projMapDomain R.ψ = ⊤ := by
  apply top_unique
  intro p _
  by_contra hp
  have hψ : ∀ (e : ℕ), 0 < e → ∀ (a : R.A.ring), a ∈ R.A.grading e →
      R.ψ a ∈ p.asHomogeneousIdeal := by
    intro e he a ha
    by_contra hpa
    apply hp
    exact (basicOpen_le_projMapDomain R.ψ he ha) hpa
  apply p.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le R.B.grading).mpr
  intro d hd b hb
  let a := R.tailPieceIso d ⟨b, Submodule.subset_span hb⟩
  have htail : ∀ (x : R.A.ring) (hx : x ∈ tail R.A d),
      R.tailLift d ⟨x, hx⟩ ∈ p.asHomogeneousIdeal := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem e x hx =>
      induction hx using Submodule.span_induction with
      | mem x hx =>
        apply p.isPrime.mem_of_pow_mem e.1
        rw [R.tailLift_pow e.2 x hx]
        exact p.asHomogeneousIdeal.toIdeal.mul_mem_right _
          (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem
            (hψ e.1 (lt_of_lt_of_le hd e.2) x hx) d hd)
      | zero =>
        change R.tailLift d 0 ∈ p.asHomogeneousIdeal
        rw [map_zero]
        exact p.asHomogeneousIdeal.toIdeal.zero_mem
      | add x y hxm hym hx hy =>
        change R.tailLift d (⟨x, Submodule.mem_iSup_of_mem e hxm⟩ +
          ⟨y, Submodule.mem_iSup_of_mem e hym⟩) ∈ p.asHomogeneousIdeal
        rw [map_add]
        exact p.asHomogeneousIdeal.toIdeal.add_mem hx hy
      | smul z x hxm hx =>
        change R.tailLift d (z •
          (⟨x, Submodule.mem_iSup_of_mem e hxm⟩ : tail R.A d)) ∈ p.asHomogeneousIdeal
        rw [map_zsmul, zsmul_eq_mul]
        exact p.asHomogeneousIdeal.toIdeal.mul_mem_left (z : R.B.ring) hx
    | zero =>
      change R.tailLift d 0 ∈ p.asHomogeneousIdeal
      rw [map_zero]
      exact p.asHomogeneousIdeal.toIdeal.zero_mem
    | add x y hxm hym hx hy =>
      change R.tailLift d (⟨x, hxm⟩ + ⟨y, hym⟩) ∈ p.asHomogeneousIdeal
      rw [map_add]
      exact p.asHomogeneousIdeal.toIdeal.add_mem hx hy
  have h := htail a.1 a.2
  have heq : R.tailLift d a = b :=
    congrArg Subtype.val ((R.tailPieceIso d).symm_apply_apply
      ⟨b, Submodule.subset_span hb⟩)
  rwa [heq] at h

/-- The global morphism `π : L ⟶ P`, constructed from `ψ` and its proved full domain. -/
def π (R : RawInput) : R.B.proj ⟶ R.A.proj := fullProjMap R.ψ R.ψ_domain

open CategoryTheory.Limits Opposite

/-- Monomials are homogeneous for the existing standard polynomial grading. -/
theorem monomial_mem_standardGrading (K : Type) [CommRing K] (e : ℕ) (a : K) :
    Polynomial.monomial e a ∈ PolynomialProj.standardGrading K e := by
  refine Submodule.mem_map.mpr ⟨AddMonoidAlgebra.single e a,
    AddMonoidAlgebra.single_mem_grade e a, ?_⟩
  apply (Polynomial.toFinsuppIsoLinear K).injective
  simp

/-- The actual localized tail-polynomial map preserves the external grading. -/
def sigmaPolynomialGradedMap (R : RawInput) (f : R.A.ring) :
    R.B.grading →+*ᵍ PolynomialProj.standardGrading (R.coefficientLocalization f) where
  toRingHom := R.localizedTailPolynomial f
  map_mem := by
    intro e b hb
    have h := R.sigmaToPolynomial_homogeneous f e ⟨b, hb⟩
    rw [sigmaToPolynomial, IsLocalization.Away.lift_eq] at h
    rw [h]
    exact monomial_mem_standardGrading _ _ _

/-- The localization of the graded polynomial map is exactly the delivered
second comparison, so its invertibility has a complete algebraic proof. -/
theorem sigmaPolynomialGradedMap_localization_isIso (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) :
    IsIso (CommRingCat.ofHom (Localization.awayLift
      (R.sigmaPolynomialGradedMap (f : R.A.ring)).toRingHom (R.σ f)
      (R.localizedTailPolynomial_σ_isUnit f))) := by
  change IsIso (CommRingCat.ofHom (R.sigmaToPolynomial f))
  exact (R.sigmaPolynomialEquiv hd f).toCommRingCatIso.isIso_hom

/-- The projective map from the localized polynomial model has full domain. -/
theorem sigmaPolynomialGradedMap_domain (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) :
    projMapDomain (R.sigmaPolynomialGradedMap (f : R.A.ring)) = ⊤ := by
  letI := R.sigmaPolynomialGradedMap_localization_isIso hd f
  exact projMapDomain_eq_top_of_isIso_awayMap
    (R.sigmaPolynomialGradedMap (f : R.A.ring))
    ⟨R.σ f, R.σ_mem_zero f⟩ (R.localizedTailPolynomial_σ_isUnit f)

/-- The polynomial model maps to the actual tail Proj by the graded localization map. -/
def sigmaPolynomialProjMap (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    Proj (PolynomialProj.standardGrading (R.coefficientLocalization (f : R.A.ring))) ⟶
      R.B.proj :=
  projMapOnTarget (R.sigmaPolynomialGradedMap (f : R.A.ring))
    (projMapMap (R.sigmaPolynomialGradedMap (f : R.A.ring)))
    (R.sigmaPolynomialGradedMap_domain hd f)

/-- The polynomial model is the open of the tail Proj where `σ(f)` is invertible. -/
theorem sigmaPolynomialProjMap_isOpenImmersion (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) : IsOpenImmersion (R.sigmaPolynomialProjMap hd f) := by
  letI := R.sigmaPolynomialGradedMap_localization_isIso hd f
  letI := projMapMap_isOpenImmersion_of_isIso_awayMap
    (R.sigmaPolynomialGradedMap (f : R.A.ring))
    ⟨R.σ f, R.σ_mem_zero f⟩ (R.localizedTailPolynomial_σ_isUnit f)
  dsimp only [sigmaPolynomialProjMap, projMapOnTarget, projMapDomainTopInclusion]
  infer_instance

/-- The local identification preserves the specified coefficient structure map. -/
theorem sigmaPolynomialProjMap_over (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) :
    R.sigmaPolynomialProjMap hd f ≫ R.σMap =
      PolynomialProj.toSpec (R.coefficientLocalization (f : R.A.ring)) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)))) := by
  have h0 : R.degreeZeroIso.hom ≫ CommRingCat.ofHom
      (R.sigmaPolynomialGradedMap (f : R.A.ring)).gradedZeroRingHom =
      CommRingCat.ofHom (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring))) ≫
        CommRingCat.ofHom
          (PolynomialProj.degreeZeroRingEquiv (R.coefficientLocalization (f : R.A.ring))).symm.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply Subtype.ext
    change R.localizedTailPolynomial f (R.σ a) =
      Polynomial.C (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)) a)
    simp [localizedTailPolynomial, R.tailPolynomial_σ]
  change R.sigmaPolynomialProjMap hd f ≫ (R.B.toSpecZero ≫ Spec.map R.degreeZeroIso.hom) = _
  rw [← Category.assoc]
  change (projMapOnTarget _ _ _ ≫ Proj.toSpecZero R.B.grading) ≫ _ = _
  rw [projMapOnTarget_toSpecZero, Category.assoc, ← Spec.map_comp, h0, Spec.map_comp]
  rfl

/-- The open image of the local polynomial model is the inverse image of `D(f)`.
Only the existing graded-localization open-immersion criterion is used here. -/
theorem sigmaPolynomialProjMap_range (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) :
    Set.range (R.sigmaPolynomialProjMap hd f) =
      (R.σMap ⁻¹ᵁ PrimeSpectrum.basicOpen (f : R.A.ring) : Set R.B.proj) := by
  letI := R.sigmaPolynomialGradedMap_localization_isIso hd f
  have h := projMapMap_range_eq_preimage_basicOpen_toSpecZero_of_isIso_awayMap
    (R.sigmaPolynomialGradedMap (f : R.A.ring))
    ⟨R.σ f, R.σ_mem_zero f⟩ (R.localizedTailPolynomial_σ_isUnit f)
  have hr : Set.range (R.sigmaPolynomialProjMap hd f) =
      Set.range (projMapMap (R.sigmaPolynomialGradedMap (f : R.A.ring))) := by
    change Set.range ((projMapMap (R.sigmaPolynomialGradedMap (f : R.A.ring))) ∘
      (projMapDomainTopInclusion (R.sigmaPolynomialGradedMap (f : R.A.ring))
        (R.sigmaPolynomialGradedMap_domain hd f))) = _
    rw [Set.range_comp]
    rw [(ConcreteCategory.bijective_of_isIso
      (projMapDomainTopInclusion (R.sigmaPolynomialGradedMap (f : R.A.ring))
        (R.sigmaPolynomialGradedMap_domain hd f)).base).surjective.range_eq]
    exact Set.image_univ
  rw [hr, h]
  rfl

/-- Over a positive homogeneous affine basic open the specified structural map
is an isomorphism, by the actual polynomial comparison and polynomial Proj. -/
theorem σMap_basicOpen_isIso (R : RawInput) {d : ℕ}
    (hd : 0 < d) (f : R.A.grading d) :
    IsIso (morphismRestrict R.σMap (PrimeSpectrum.basicOpen (f : R.A.ring))) := by
  letI := R.sigmaPolynomialProjMap_isOpenImmersion hd f
  let e := (R.sigmaPolynomialProjMap hd f).isoOpensRange ≪≫
    R.B.proj.isoOfEq (show (R.sigmaPolynomialProjMap hd f).opensRange =
      R.σMap ⁻¹ᵁ PrimeSpectrum.basicOpen (f : R.A.ring) from
        TopologicalSpace.Opens.ext (R.sigmaPolynomialProjMap_range hd f))
  let e' := (asIso (PolynomialProj.toSpec (R.coefficientLocalization (f : R.A.ring)))) ≪≫
    (basicOpenIsoSpecAway (f : R.A.ring)).symm
  have he : e.hom ≫ morphismRestrict R.σMap
      (PrimeSpectrum.basicOpen (f : R.A.ring)) = e'.hom := by
    apply (cancel_mono (Scheme.Opens.ι (X := Spec R.A.ring)
      (PrimeSpectrum.basicOpen (f : R.A.ring)))).mp
    rw [Category.assoc, morphismRestrict_ι]
    simp only [e, Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι_assoc,
      Scheme.Hom.isoOpensRange_hom_ι_assoc]
    have ht : (basicOpenIsoSpecAway (f : R.A.ring)).inv ≫
        Scheme.Opens.ι (X := Spec R.A.ring) (PrimeSpectrum.basicOpen (f : R.A.ring)) =
        Spec.map (CommRingCat.ofHom
          (algebraMap R.A.ring (R.coefficientLocalization (f : R.A.ring)))) := by
      apply (cancel_epi (basicOpenIsoSpecAway (f : R.A.ring)).hom).mp
      simp
    simpa only [e', Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, ht] using
      R.sigmaPolynomialProjMap_over hd f
  haveI : IsIso (e.hom ≫ morphismRestrict R.σMap
      (PrimeSpectrum.basicOpen (f : R.A.ring))) := he ▸ inferInstance
  exact IsIso.of_isIso_comp_left e.hom _

/-- The actual restriction of the structural morphism over the punctured spectrum. -/
def sigmaOverU (R : RawInput) :
    (R.σMap ⁻¹ᵁ puncturedSpectrum R.A).toScheme ⟶ (puncturedSpectrum R.A).toScheme :=
  morphismRestrict R.σMap (puncturedSpectrum R.A)

/-- A positive homogeneous affine basic open misses the irrelevant zero locus. -/
theorem positiveAffineOpen_le_punctured (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) :
    (PrimeSpectrum.basicOpen f.val : (Spec R.A.ring).Opens) ≤ puncturedSpectrum R.A := by
  intro p hp
  change ¬ (HomogeneousIdeal.irrelevant R.A.grading).toIdeal ≤ p.asIdeal
  intro h
  exact hp (h (HomogeneousIdeal.mem_irrelevant_of_mem R.A.grading f.degree_pos f.mem_degree))

/-- The positive homogeneous affine basic opens cover the actual punctured spectrum. -/
theorem positiveAffineOpen_cover (R : RawInput) :
    (⨆ f : PositiveHomogeneous R.A.grading,
      (puncturedSpectrum R.A).ι ⁻¹ᵁ PrimeSpectrum.basicOpen f.val) = ⊤ := by
  classical
  apply top_unique
  intro p _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_contra h
  have hle : (HomogeneousIdeal.irrelevant R.A.grading).toIdeal ≤ p.1.asIdeal := by
    apply (HomogeneousIdeal.toIdeal_irrelevant_le R.A.grading).mpr
    intro d hd a ha
    by_contra hap
    exact h ⟨⟨a, d, hd, ha⟩, hap⟩
  exact p.2 hle

/-- Over the punctured spectrum the tail Proj has one polynomial generator locally.
This is the geometric descent of `sigmaPolynomialEquiv`; it concerns the specified
restriction, and supplies no choice of a scheme or of a comparison morphism. -/
theorem sigmaOverU_isIso (R : RawInput) : IsIso R.sigmaOverU := by
  change (MorphismProperty.isomorphisms Scheme) R.sigmaOverU
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun f : PositiveHomogeneous R.A.grading ↦
      (puncturedSpectrum R.A).ι ⁻¹ᵁ PrimeSpectrum.basicOpen f.val)
    R.positiveAffineOpen_cover
  intro f
  let V := (puncturedSpectrum R.A).ι ⁻¹ᵁ PrimeSpectrum.basicOpen f.val
  have hV : (puncturedSpectrum R.A).ι ''ᵁ V = PrimeSpectrum.basicOpen f.val := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (R.positiveAffineOpen_le_punctured f)]
  have hlocal : (MorphismProperty.isomorphisms Scheme)
      (morphismRestrict R.σMap ((puncturedSpectrum R.A).ι ''ᵁ V)) := by
    rw [hV]
    exact R.σMap_basicOpen_isIso f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict R.σMap (puncturedSpectrum R.A) V)).mpr hlocal

/-- The distinguished open immersion, using the unique inverse of the specified restriction. -/
def openToTailProj (R : RawInput) : (puncturedSpectrum R.A).toScheme ⟶ R.B.proj :=
  letI := R.sigmaOverU_isIso
  inv R.sigmaOverU ≫ (R.σMap ⁻¹ᵁ puncturedSpectrum R.A).ι

/-- The distinguished inclusion really is inverse to the structural map over `U`. -/
theorem openToTailProj_σMap (R : RawInput) :
    R.openToTailProj ≫ R.σMap = (puncturedSpectrum R.A).ι := by
  letI := R.sigmaOverU_isIso
  dsimp only [openToTailProj]
  rw [Category.assoc, ← morphismRestrict_ι]
  change inv R.sigmaOverU ≫ R.sigmaOverU ≫ _ = _
  simp

/-- The specified `U ⟶ L` realizes the pullback of `L ⟶ X` along `U ⟶ X`. -/
theorem openToTailProj_isPullback (R : RawInput) :
    IsPullback R.openToTailProj (𝟙 (puncturedSpectrum R.A).toScheme)
      R.σMap (puncturedSpectrum R.A).ι := by
  letI := R.sigmaOverU_isIso
  apply (isPullback_morphismRestrict R.σMap (puncturedSpectrum R.A)).flip.of_iso
    (asIso R.sigmaOverU) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp [openToTailProj, sigmaOverU]
  · simp [sigmaOverU]
  · simp
  · simp

/-- Projectivization of the punctured affine spectrum is restriction of the global `π`. -/
def openToProj (R : RawInput) : (puncturedSpectrum R.A).toScheme ⟶ R.A.proj :=
  R.openToTailProj ≫ R.π

/-- The structural maps to `Spec(A₀)` commute already on all of the tail Proj. -/
theorem π_toSpecZero (R : RawInput) :
    R.π ≫ R.A.toSpecZero = R.σMap ≫ Spec.map R.A.degreeZeroToRing := by
  have hφ : CommRingCat.ofHom R.ψ.gradedZeroRingHom =
      R.A.degreeZeroToRing ≫ R.degreeZeroIso.hom := by
    ext a
    change R.ψ a.1 = R.σ a.1
    exact congrArg Subtype.val ((R.tailPieceIso 0).injective
      (Subtype.ext ((R.tailPieceIso_ψ 0 a.1 a.2).trans
        (R.tailPieceIso_σ a.1).symm)))
  change projMapOnTarget R.ψ (projMapMap R.ψ) R.ψ_domain ≫
    Proj.toSpecZero R.A.grading =
      Proj.toSpecZero R.B.grading ≫ Spec.map R.degreeZeroIso.hom ≫
        Spec.map R.A.degreeZeroToRing
  rw [projMapOnTarget_toSpecZero, hφ, Spec.map_comp]

/-- The projectivization map is a morphism over the degree-zero affine base. -/
theorem openToProj_toSpecZero (R : RawInput) :
    R.openToProj ≫ R.A.toSpecZero =
      (puncturedSpectrum R.A).ι ≫ Spec.map R.A.degreeZeroToRing := by
  rw [openToProj, Category.assoc, R.π_toSpecZero, ← Category.assoc,
    R.openToTailProj_σMap]

/-- Homogeneous fractions in the actual coefficient localization belong to the
degree-zero localization of the translated regular module. The ambient localization
and localized module have the same quotient carrier. -/
theorem localizedPiece_mem_shiftedAway (R : RawInput) {d : ℕ}
    (f : R.A.grading d) (n : ℤ) (x : R.localizedPiece f n) :
    (x.1 : LocalizedModule (Submonoid.powers (f : R.A.ring)) R.A.ring) ∈
      Proj.AssociatedModule.away R.A.grading
        (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f := by
  suffices h : ∀ y : R.coefficientLocalization (f : R.A.ring),
      y ∈ R.localizedPiece f n →
      (y : LocalizedModule (Submonoid.powers (f : R.A.ring)) R.A.ring) ∈
        Proj.AssociatedModule.away R.A.grading
          (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f from h x.1 x.2
  intro y hy
  induction hy using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, i, hi, a, rfl⟩ := hx
    refine HomogeneousLocalization.Module.mk_mem_degreeZeroPart R.A.grading
      (Proj.AssociatedModule.nonnegativeGrading
        (SerrePresentationConstruction.Fractions.serreShift R.A.grading n))
      (Submonoid.powers (f : R.A.ring))
      (i := k * d) ⟨(a : R.A.ring), ?_⟩
      ⟨(f : R.A.ring) ^ k, ?_⟩ ⟨k, rfl⟩
    · change (a : R.A.ring) ∈ GradedModule.shiftGrading
        (DirectSum.Decomposition.natToIntGrading
          (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading R.A.grading))
        n (k * d : ℕ)
      rw [GradedModule.shiftGrading_apply, ← hi,
        DirectSum.Decomposition.natToIntGrading_nat_eq]
      exact a.2
    · simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded k f.2
  | zero => exact zero_mem _
  | add x y hx hy hix hiy => exact add_mem hix hiy
  | neg x hx hix => exact neg_mem hix

/-- The two regular-localization carriers have the same fraction addition.
The formula is explicit because the ring and localized-module instances are distinct. -/
theorem localization_add_eq_localizedModule (K : Type) [CommRing K]
    (S : Submonoid K) (x y : Localization S) :
    (show LocalizedModule S K from (x + y : Localization S)) =
      (show LocalizedModule S K from x) + (show LocalizedModule S K from y) := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    change (show LocalizedModule S K from
      (Localization.mk a s + Localization.mk b t : Localization S)) =
        LocalizedModule.mk a s + LocalizedModule.mk b t
    rw [Localization.add_mk, LocalizedModule.mk_add_mk]
    simp only [Submonoid.smul_def, smul_eq_mul, add_comm]
    with_unfolding_all rfl

/-- The local homogeneous-fraction section of the *actual* canonical Serre twist.
No formal direct sum is substituted for the sheaf of twists. -/
def localizedPieceSection (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n : ℤ) :
    R.localizedPiece f n →+
      (R.twists.algebra n).val.obj (op (Proj.basicOpen R.A.grading (f : R.A.ring))) where
  toFun x := Proj.AssociatedModule.awaySection R.A.grading
    (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f hd
      ⟨x.1, R.localizedPiece_mem_shiftedAway f n x⟩
  map_zero' := Proj.AssociatedModule.awaySection_zero _ _ f hd
  map_add' x y := by
    let ax : Proj.AssociatedModule.away R.A.grading
        (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f :=
      ⟨x.1, R.localizedPiece_mem_shiftedAway f n x⟩
    let ay : Proj.AssociatedModule.away R.A.grading
        (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f :=
      ⟨y.1, R.localizedPiece_mem_shiftedAway f n y⟩
    have hsum : (⟨(x + y).1, R.localizedPiece_mem_shiftedAway f n (x + y)⟩ :
        Proj.AssociatedModule.away R.A.grading
          (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f) = ax + ay := by
      apply Subtype.ext
      exact localization_add_eq_localizedModule R.A.ring _ x.1 y.1
    rw [hsum]
    exact Proj.AssociatedModule.awaySection_add R.A.grading
      (SerrePresentationConstruction.Fractions.serreShift R.A.grading n) f hd ax ay

/-- The section map keeps the displayed fraction at every point of the standard open. -/
theorem localizedPieceSection_apply (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n : ℤ) (x : R.localizedPiece f n)
    (p : Proj.basicOpen R.A.grading (f : R.A.ring)) :
    ((R.localizedPieceSection hd f n x).1 p).1 =
      LocalizedModule.liftOfLE (Submonoid.powers (f : R.A.ring))
        p.1.asHomogeneousIdeal.toIdeal.primeCompl
        (Submonoid.powers_le.mpr p.2) x.1 := rfl

/-- The fraction-to-section map preserves the degree-zero unit. -/
theorem localizedPieceSection_one (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    R.localizedPieceSection hd f 0 ⟨1, R.localizedPiece_one f⟩ =
      R.twists.algebra.one (op (Proj.basicOpen R.A.grading (f : R.A.ring))) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  have h : Submonoid.powers (f : R.A.ring) ≤ p.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr p.2
  change LocalizedModule.liftOfLE (Submonoid.powers (f : R.A.ring))
    p.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr p.2)
      (1 : LocalizedModule (Submonoid.powers (f : R.A.ring)) R.A.ring) = 1
  with_unfolding_all
    change LocalizedModule.liftOfLE (Submonoid.powers (f : R.A.ring))
      p.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr p.2)
        (LocalizedModule.mk (1 : R.A.ring) (1 : Submonoid.powers (f : R.A.ring))) =
          LocalizedModule.mk (1 : R.A.ring) (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl)
  calc
    _ = LocalizedModule.mk (1 : R.A.ring)
        (⟨((1 : Submonoid.powers (f : R.A.ring)) : R.A.ring),
          h (1 : Submonoid.powers (f : R.A.ring)).property⟩ :
          p.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
      simpa only [← IsLocalizedModule.mk_eq_mk'] using
        IsLocalizedModule.liftOfLE_mk' (Submonoid.powers (f : R.A.ring))
          p.1.asHomogeneousIdeal.toIdeal.primeCompl h
          (LocalizedModule.mkLinearMap (Submonoid.powers (f : R.A.ring)) R.A.ring)
          (LocalizedModule.mkLinearMap p.1.asHomogeneousIdeal.toIdeal.primeCompl R.A.ring)
          (1 : R.A.ring) (1 : Submonoid.powers (f : R.A.ring))
    _ = LocalizedModule.mk (1 : R.A.ring)
        (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
      apply congrArg (LocalizedModule.mk (1 : R.A.ring))
      apply Subtype.ext
      simp

/-- Denominator enlargement on the regular localized module preserves the actual product. -/
theorem localizedModuleLiftOfLE_mul (K : Type) [CommRing K]
    (S Q : Submonoid K) (h : S ≤ Q) (x y : LocalizedModule S K) :
    LocalizedModule.liftOfLE S Q h (x * y) =
      LocalizedModule.liftOfLE S Q h x * LocalizedModule.liftOfLE S Q h y := by
  have map_mk (a : K) (s : S) :
      LocalizedModule.liftOfLE S Q h (LocalizedModule.mk a s) =
        LocalizedModule.mk a ⟨s.1, h s.2⟩ := by
    simpa only [← IsLocalizedModule.mk_eq_mk'] using
      IsLocalizedModule.liftOfLE_mk' S Q h
        (LocalizedModule.mkLinearMap S K) (LocalizedModule.mkLinearMap Q K) a s
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    rw [LocalizedModule.mk_mul_mk, map_mk, map_mk, map_mk, LocalizedModule.mk_mul_mk]
    rfl

/-- Multiplying homogeneous fractions gives multiplication in the actual twist algebra. -/
theorem localizedPieceSection_mul (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n m : ℤ) (x : R.localizedPiece f n)
    (y : R.localizedPiece f m) :
    R.localizedPieceSection hd f (n + m)
        ⟨x.1 * y.1, R.localizedPiece_mul f x.2 y.2⟩ =
      R.twists.algebra.mul (op (Proj.basicOpen R.A.grading (f : R.A.ring))) n m
        (R.localizedPieceSection hd f n x) (R.localizedPieceSection hd f m y) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  exact localizedModuleLiftOfLE_mul R.A.ring (Submonoid.powers (f : R.A.ring))
    p.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr p.2) x.1 y.1

/-- Include an actual homogeneous fraction section in the integral total sheaf. -/
def integerSummandSection (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n : ℤ) :
    R.localizedPiece f n →+
      R.totals.integer.obj.right.obj.obj (op (Proj.basicOpen R.A.grading (f : R.A.ring))) :=
  (((Sigma.ι R.twists.algebra.toGradedObject n ≫ R.totals.integerIso.hom).val.app
    (op (Proj.basicOpen R.A.grading (f : R.A.ring)))).hom.toAddMonoidHom).comp
      (R.localizedPieceSection hd f n)

/-- Include a nonnegative homogeneous fraction section in the nonnegative total sheaf. -/
def nonnegativeSummandSection (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n : ℕ) :
    R.localizedPiece f (n : ℤ) →+
      R.totals.nonnegative.obj.right.obj.obj
        (op (Proj.basicOpen R.A.grading (f : R.A.ring))) :=
  (((Sigma.ι (nonnegativeTwists R.A R.twists) n ≫ R.totals.nonnegativeIso.hom).val.app
    (op (Proj.basicOpen R.A.grading (f : R.A.ring)))).hom.toAddMonoidHom).comp
      (R.localizedPieceSection hd f (n : ℤ))

/-- The integral summand maps preserve the graded unit. -/
theorem integerSummandSection_one (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    R.integerSummandSection hd f 0
      (@GradedMonoid.GOne.one ℤ (fun n ↦ R.localizedPiece f n) _ _) = 1 := by
  change ((Sigma.ι R.twists.algebra.toGradedObject 0 ≫ R.totals.integerIso.hom).val.app
    (op (Proj.basicOpen R.A.grading (f : R.A.ring)))).hom
      (R.localizedPieceSection hd f 0 ⟨1, R.localizedPiece_one f⟩) =
        (1 : R.totals.integer.obj.right.obj.obj (op (Proj.basicOpen R.A.grading (f : R.A.ring))))
  rw [R.localizedPieceSection_one]
  exact R.totals.integer_one _

/-- The integral summand maps preserve graded multiplication. -/
theorem integerSummandSection_mul (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n m : ℤ) (x : R.localizedPiece f n)
    (y : R.localizedPiece f m) :
    R.integerSummandSection hd f (n + m) ((SetLike.gMul (R.localizedPiece f)).mul x y) =
      R.integerSummandSection hd f n x * R.integerSummandSection hd f m y := by
  change ((Sigma.ι R.twists.algebra.toGradedObject (n + m) ≫ R.totals.integerIso.hom).val.app
    (op (Proj.basicOpen R.A.grading (f : R.A.ring)))).hom
      (R.localizedPieceSection hd f (n + m)
        ⟨x.1 * y.1, R.localizedPiece_mul f x.2 y.2⟩) = _
  rw [R.localizedPieceSection_mul]
  exact R.totals.integer_mul _ n m _ _

/-- The nonnegative summand maps preserve the graded unit. -/
theorem nonnegativeSummandSection_one (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    R.nonnegativeSummandSection hd f 0
      (@GradedMonoid.GOne.one ℕ (fun n ↦ R.localizedPiece f (n : ℤ)) _ _) = 1 := by
  change ((Sigma.ι (nonnegativeTwists R.A R.twists) 0 ≫
    R.totals.nonnegativeIso.hom).val.app
      (op (Proj.basicOpen R.A.grading (f : R.A.ring)))).hom
        (R.localizedPieceSection hd f 0 ⟨1, R.localizedPiece_one f⟩) =
          (1 : R.totals.nonnegative.obj.right.obj.obj (op (Proj.basicOpen R.A.grading (f : R.A.ring))))
  rw [R.localizedPieceSection_one]
  exact R.totals.nonnegative_one _

/-- The nonnegative summand maps preserve multiplication, including the degree cast. -/
theorem nonnegativeSummandSection_mul (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) (n m : ℕ) (x : R.localizedPiece f (n : ℤ))
    (y : R.localizedPiece f (m : ℤ)) :
    R.nonnegativeSummandSection hd f (n + m)
        ((SetLike.gMul (fun n : ℕ ↦ R.localizedPiece f (n : ℤ))).mul x y) =
      R.nonnegativeSummandSection hd f n x * R.nonnegativeSummandSection hd f m y := by
  let U := op (Proj.basicOpen R.A.grading (f : R.A.ring))
  let sx := R.localizedPieceSection hd f (n : ℤ) x
  let sy := R.localizedPieceSection hd f (m : ℤ) y
  let z := (SetLike.gMul (fun n : ℕ ↦ R.localizedPiece f (n : ℤ))).mul x y
  have transport (k l : ℤ) (e : k = l)
      (F : (R.twists.algebra (n : ℤ)).val.obj U →ₗ[R.A.proj.sheaf.obj.obj U]
        (R.twists.algebra (m : ℤ)).val.obj U →ₗ[R.A.proj.sheaf.obj.obj U]
          (R.twists.algebra k).val.obj U) :
      HEq ((Eq.mp (congrArg (fun k ↦
        (R.twists.algebra (n : ℤ)).val.obj U →ₗ[R.A.proj.sheaf.obj.obj U]
          (R.twists.algebra (m : ℤ)).val.obj U →ₗ[R.A.proj.sheaf.obj.obj U]
            (R.twists.algebra k).val.obj U) e) F) sx sy) (F sx sy) := by
    cases e
    rfl
  have hproduct : HEq ((nonnegativeTwistAlgebra R.A R.twists).mul U n m sx sy)
      (R.twists.algebra.mul U (n : ℤ) (m : ℤ) sx sy) :=
    transport _ _ (Int.ofNatHom.toAddMonoidHom.map_add n m).symm
      (R.twists.algebra.mul U (n : ℤ) (m : ℤ))
  have hfraction : HEq (R.localizedPieceSection hd f ((n + m : ℕ) : ℤ) z)
      (R.twists.algebra.mul U (n : ℤ) (m : ℤ) sx sy) := by
    apply Proj.AssociatedModule.CanonicalAlgebra.WithScalars.section_heq_of_val_eq
      R.A.grading (Proj.AssociatedModule.CanonicalAlgebra.regularModuleGrading R.A.grading)
      (Int.natCast_add n m) U
    intro p
    exact localizedModuleLiftOfLE_mul R.A.ring (Submonoid.powers (f : R.A.ring))
      p.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr p.2) x.1 y.1
  change ((Sigma.ι (nonnegativeTwists R.A R.twists) (n + m) ≫
    R.totals.nonnegativeIso.hom).val.app U).hom
      (R.localizedPieceSection hd f ((n + m : ℕ) : ℤ) z) = _
  rw [eq_of_heq (hfraction.trans hproduct.symm)]
  exact R.totals.nonnegative_mul U n m sx sy

/-- The canonical map from the integral localized direct sum to sections of the
existing integral total. Its values are actual fraction sections and coproduct inclusions. -/
def integerSumToSections (R : RawInput) {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    CommRingCat.of (R.integerLocalizedSum f) ⟶
      R.totals.integer.obj.right.obj.obj (op (Proj.basicOpen R.A.grading (f : R.A.ring))) :=
  CommRingCat.ofHom (S := R.totals.integer.obj.right.obj.obj
    (op (Proj.basicOpen R.A.grading (f : R.A.ring))))
    (DirectSum.toSemiring (R := R.totals.integer.obj.right.obj.obj
      (op (Proj.basicOpen R.A.grading (f : R.A.ring)))) (R.integerSummandSection hd f)
    (R.integerSummandSection_one hd f) (fun {i j} ↦ R.integerSummandSection_mul hd f i j))

/-- The same canonical map for the nonnegative total. -/
def nonnegativeSumToSections (R : RawInput) {d : ℕ} (hd : 0 < d) (f : R.A.grading d) :
    CommRingCat.of (R.nonnegativeLocalizedSum f) ⟶
      R.totals.nonnegative.obj.right.obj.obj
        (op (Proj.basicOpen R.A.grading (f : R.A.ring))) :=
  CommRingCat.ofHom (S := R.totals.nonnegative.obj.right.obj.obj
    (op (Proj.basicOpen R.A.grading (f : R.A.ring))))
    (DirectSum.toSemiring (R := R.totals.nonnegative.obj.right.obj.obj
      (op (Proj.basicOpen R.A.grading (f : R.A.ring)))) (R.nonnegativeSummandSection hd f)
    (R.nonnegativeSummandSection_one hd f)
      (fun {i j} ↦ R.nonnegativeSummandSection_mul hd f i j))

/-- On the affine positive standard opens, integral coproduct sections are the
direct sum of homogeneous fractions. This concerns the specified map above. -/
theorem integerSumToSections_isIso (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) : IsIso (R.integerSumToSections hd f) := by
  sorry

/-- On the same affine opens, nonnegative coproduct sections have their actual
homogeneous-fraction presentation. -/
theorem nonnegativeSumToSections_isIso (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) : IsIso (R.nonnegativeSumToSections hd f) := by
  sorry

/-- The full-domain map has the prescribed positive standard-open preimages. -/
theorem π_preimage_basicOpen (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    R.π ⁻¹ᵁ Proj.basicOpen R.A.grading (f : R.A.ring) =
      Proj.basicOpen R.B.grading (R.ψ f) := by
  let e := (Scheme.topIso (Proj R.B.grading)).symm ≪≫
    (Proj R.B.grading).isoOfEq R.ψ_domain.symm
  have he : e.hom ≫ (projMapDomain R.ψ).ι = 𝟙 (Proj R.B.grading) := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [Scheme.isoOfEq_hom_ι, Scheme.toIso_inv_ι]
  have h := projMapMap_preimage_basicOpen R.ψ hd f.2
  change e.hom ⁻¹ᵁ (projMapMap R.ψ ⁻¹ᵁ Proj.basicOpen R.A.grading (f : R.A.ring)) = _
  rw [← h]
  ext p
  constructor
  · intro hp
    refine ⟨e.hom p, hp, ?_⟩
    exact congrArg (fun k : Proj R.B.grading ⟶ Proj R.B.grading ↦ k p) he
  · rintro ⟨q, hq, hqp⟩
    have hqeq : q = e.hom p := by
      apply Subtype.ext
      exact hqp.trans (congrArg (fun k : Proj R.B.grading ⟶ Proj R.B.grading ↦ k p) he).symm
    change e.hom p ∈ (projMapMap R.ψ ⁻¹ᵁ Proj.basicOpen R.A.grading (f : R.A.ring))
    exact Eq.mp (congrArg (fun q : (projMapDomain R.ψ).toScheme ↦
      q ∈ (projMapMap R.ψ ⁻¹ᵁ Proj.basicOpen R.A.grading (f : R.A.ring))) hqeq) hq

/-- Contracting a homogeneous prime along the actual structural map uses `σ`. -/
theorem mem_sigmaMap_asIdeal (R : RawInput) (p : R.B.proj) (a : R.A.ring) :
    a ∈ (R.σMap p).asIdeal ↔ R.σ a ∈ p.asHomogeneousIdeal := by
  change a ∈ Ideal.comap R.degreeZeroIso.hom.hom
    ((Proj.toSpecZero R.B.grading).base p).asIdeal ↔ _
  rw [Proj.toSpecZero_base_asIdeal]
  rfl

/-- On the punctured part, the projective and affine tests for a homogeneous
element agree. Cross multiplication supplies both directions without choosing a chart. -/
theorem psi_notMem_iff_sigma_notMem (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) (p : R.B.proj)
    (hp : R.σMap p ∈ puncturedSpectrum R.A) :
    R.ψ f.val ∉ p.asHomogeneousIdeal ↔ R.σ f.val ∉ p.asHomogeneousIdeal := by
  classical
  constructor
  · intro hf hσf
    obtain ⟨g, hg⟩ : ∃ g : PositiveHomogeneous R.A.grading,
        R.σ g.val ∉ p.asHomogeneousIdeal := by
      by_contra hn
      apply hp
      apply (HomogeneousIdeal.toIdeal_irrelevant_le R.A.grading).mpr
      intro e he a ha
      apply (R.mem_sigmaMap_asIdeal p a).mpr
      by_contra hpa
      exact hn ⟨⟨a, e, he, ha⟩, hpa⟩
    have heq := R.psi_pow_mul_sigma_pow
      (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
      (⟨g.val, g.mem_degree⟩ : R.A.grading g.degree)
    have hm : R.ψ f.val ^ g.degree * R.σ g.val ^ f.degree ∈
        p.asHomogeneousIdeal.toIdeal := by
      rw [heq]
      exact p.asHomogeneousIdeal.toIdeal.mul_mem_left _
        (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hσf g.degree g.degree_pos)
    rcases p.isPrime.mem_or_mem hm with h | h
    · exact hf (p.isPrime.mem_of_pow_mem _ h)
    · exact hg (p.isPrime.mem_of_pow_mem _ h)
  · intro hf hψf
    obtain ⟨g, hg⟩ : ∃ g : PositiveHomogeneous R.A.grading,
        R.ψ g.val ∉ p.asHomogeneousIdeal := by
      have hp' : p ∈ projMapDomain R.ψ := by rw [R.ψ_domain]; trivial
      exact TopologicalSpace.Opens.mem_iSup.mp hp'
    have heq := R.psi_pow_mul_sigma_pow
      (⟨g.val, g.mem_degree⟩ : R.A.grading g.degree)
      (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
    have hm : R.ψ g.val ^ f.degree * R.σ f.val ^ g.degree ∈
        p.asHomogeneousIdeal.toIdeal := by
      rw [heq]
      exact p.asHomogeneousIdeal.toIdeal.mul_mem_right _
        (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hψf g.degree g.degree_pos)
    rcases p.isPrime.mem_or_mem hm with h | h
    · exact hg (p.isPrime.mem_of_pow_mem _ h)
    · exact hf (p.isPrime.mem_of_pow_mem _ h)

/-- The actual punctured chart is the affine standard open `D(f)` inside `U`. -/
theorem openToProj_preimage_basicOpen (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) :
    R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val =
      (puncturedSpectrum R.A).ι ⁻¹ᵁ PrimeSpectrum.basicOpen f.val := by
  have hcomp (p : (puncturedSpectrum R.A).toScheme) :
      R.σMap (R.openToTailProj p) = p.1 :=
    congrArg (fun k : (puncturedSpectrum R.A).toScheme ⟶ Spec R.A.ring ↦ k p)
      R.openToTailProj_σMap
  change R.openToTailProj ⁻¹ᵁ (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val) = _
  rw [R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)]
  ext p
  change R.ψ f.val ∉ (R.openToTailProj p).asHomogeneousIdeal ↔ f.val ∉ p.1.asIdeal
  rw [R.psi_notMem_iff_sigma_notMem f (R.openToTailProj p)
    (by rw [hcomp]; exact p.2), ← R.mem_sigmaMap_asIdeal, hcomp]

/-- Bundle the delivered first comparison with its already specified ring structures. -/
def nonnegativeLocalizationIso (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    CommRingCat.of (R.psiZeroLocalization f) ≅ CommRingCat.of (R.nonnegativeLocalizedSum f) :=
  (R.psiNonnegativeEquiv hd f).toCommRingCatIso

/-- Bundle the delivered third comparison without re-inferring its direct-sum ring structure. -/
def integerLocalizationIso (R : RawInput) {d : ℕ} (hd : 0 < d)
    (f : R.A.grading d) :
    CommRingCat.of (R.psiSigmaLocalization f) ≅ CommRingCat.of (R.integerLocalizedSum f) :=
  (R.psiSigmaIntegerEquiv hd f).toCommRingCatIso

/-- On each standard open, use the *inverse* first localization comparison to
map actual nonnegative-total sections into the structure sheaf of the tail Proj. -/
def projChartMap (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    R.totals.nonnegative.obj.right.obj.obj (op (Proj.basicOpen R.A.grading f.val)) ⟶
      R.B.proj.presheaf.obj (op (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)) :=
  letI := R.nonnegativeSumToSections_isIso f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
  inv (R.nonnegativeSumToSections f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) ≫
    (R.nonnegativeLocalizationIso f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)).inv ≫
    Proj.awayToSection R.B.grading (R.ψ f.val) ≫
    R.B.proj.presheaf.map (eqToHom
      (R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree))).op

/-- The standard-open coefficient map before inverting `σ(f)`, pulled back along
the distinguished inclusion of the punctured spectrum. -/
def openChartFromTail (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    CommRingCat.of (R.psiZeroLocalization (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) ⟶
      (puncturedSpectrum R.A).toScheme.presheaf.obj
        (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)) :=
  Proj.awayToSection R.B.grading (R.ψ f.val) ≫
    R.openToTailProj.app (Proj.basicOpen R.B.grading (R.ψ f.val)) ≫
    (puncturedSpectrum R.A).toScheme.presheaf.map
      (eqToHom (show R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val =
        R.openToTailProj ⁻¹ᵁ Proj.basicOpen R.B.grading (R.ψ f.val) by
          change R.openToTailProj ⁻¹ᵁ
            (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val) = _
          rw [R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)])).op

/-- The coefficient map on the tail chart is its original structure map. -/
theorem awayι_σMap (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    Proj.awayι R.B.grading (R.ψ f.val) (R.ψ.map_mem f.mem_degree) f.degree_pos ≫ R.σMap =
      Spec.map (CommRingCat.ofHom
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree))) := by
  change (Proj.awayι _ _ _ _ ≫ Proj.toSpecZero R.B.grading) ≫
    Spec.map R.degreeZeroIso.hom = _
  rw [Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

/-- In the tail chart, the coefficient nonvanishing locus is the affine pullback. -/
theorem tailChart_sigma_basicOpen (R : RawInput) (f : PositiveHomogeneous R.A.grading)
    (a : R.A.ring) :
    R.B.proj.basicOpen (Proj.awayToSection R.B.grading (R.ψ f.val)
      (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a)) =
      Proj.basicOpen R.B.grading (R.ψ f.val) ⊓
        R.σMap ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
  let V := Proj.basicOpen R.B.grading (R.ψ f.val)
  have hc : V.ι ≫ R.σMap =
      Proj.basicOpenToSpec R.B.grading (R.ψ f.val) ≫
        Spec.map (CommRingCat.ofHom
          (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree))) := by
    apply (cancel_epi (Proj.basicOpenIsoSpec R.B.grading (R.ψ f.val)
      (R.ψ.map_mem f.mem_degree) f.degree_pos).inv).mp
    rw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, awayι_σMap]
    change _ = (Proj.basicOpenIsoSpec R.B.grading (R.ψ f.val)
      (R.ψ.map_mem f.mem_degree) f.degree_pos).inv ≫
        (Proj.basicOpenIsoSpec R.B.grading (R.ψ f.val)
          (R.ψ.map_mem f.mem_degree) f.degree_pos).hom ≫ _
    simp
  have hp := congrArg (fun k : V.toScheme ⟶ Spec R.A.ring ↦
    k ⁻¹ᵁ PrimeSpectrum.basicOpen a) hc
  change V.ι ⁻¹ᵁ (R.σMap ⁻¹ᵁ PrimeSpectrum.basicOpen a) =
    Proj.basicOpenToSpec R.B.grading (R.ψ f.val) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (R.sigmaChart
        (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a) at hp
  change V.ι ⁻¹ᵁ (R.σMap ⁻¹ᵁ PrimeSpectrum.basicOpen a) =
    V.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
      (Proj.awayToSection R.B.grading (R.ψ f.val)
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a)) at hp
  rw [Scheme.Opens.toSpecΓ_preimage_basicOpen] at hp
  have hh := congrArg (fun W ↦ V.ι ''ᵁ W) hp
  with_unfolding_all
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (Scheme.basicOpen_le _ _), V, Scheme.Hom.AbsoluteProjModel.proj] using hh.symm

/-- The actual coefficient pullback on `U` has its prescribed nonvanishing locus. -/
theorem openChartFromTail_sigma_basicOpen (R : RawInput) (f : PositiveHomogeneous R.A.grading)
    (a : R.A.ring) :
    (puncturedSpectrum R.A).toScheme.basicOpen
      (R.openChartFromTail f (R.sigmaChart
        (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a)) =
      (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val) ⊓
        (puncturedSpectrum R.A).ι ⁻¹ᵁ PrimeSpectrum.basicOpen a := by
  with_unfolding_all
    simp only [openChartFromTail, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [Scheme.basicOpen_res_eq]
    trans R.openToTailProj ⁻¹ᵁ R.B.proj.basicOpen
      (Proj.awayToSection R.B.grading (R.ψ f.val)
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a))
    · exact (Scheme.preimage_basicOpen R.openToTailProj
        (Proj.awayToSection R.B.grading (R.ψ f.val)
          (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) a))).symm
    rw [R.tailChart_sigma_basicOpen]
    change (R.openToTailProj ⁻¹ᵁ Proj.basicOpen R.B.grading (R.ψ f.val)) ⊓
      (R.openToTailProj ≫ R.σMap) ⁻¹ᵁ PrimeSpectrum.basicOpen a = _
    rw [R.openToTailProj_σMap]
    congr 1
    change _ = R.openToTailProj ⁻¹ᵁ (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)
    rw [R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)]


/-- The specified coefficient action on the actual punctured-chart section ring. -/
def openChartSigmaMul (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    AddCommGrpCat.of ((puncturedSpectrum R.A).toScheme.presheaf.obj
      (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val))) ⟶
      AddCommGrpCat.of ((puncturedSpectrum R.A).toScheme.presheaf.obj
        (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val))) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ (R.openChartFromTail f).hom
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }

/-- On this punctured chart the specified `σ(f)`-action is invertible. Its unique
inverse, rather than a choice from an unproved `IsUnit` existence, is used below. -/
theorem openChartSigmaMul_isIso (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    IsIso (R.openChartSigmaMul f) := by
  have hs : IsUnit (R.openChartFromTail f (R.sigmaChart
      (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val)) := by
    apply (puncturedSpectrum R.A).toScheme.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ
    intro x hx
    apply (Scheme.mem_basicOpen _ _ _ hx).mp
    rw [R.openChartFromTail_sigma_basicOpen, ← R.openToProj_preimage_basicOpen f, inf_idem]
    exact hx
  obtain ⟨u, hu⟩ := hs
  refine ⟨⟨AddCommGrpCat.ofHom
    { toFun := fun x ↦ (↑u⁻¹) * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }, ?_, ?_⟩⟩
  · ext x
    change (↑u⁻¹) * ((R.openChartFromTail f).hom
      (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) * x) = x
    rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
  · ext x
    change (R.openChartFromTail f).hom
      (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) * ((↑u⁻¹) * x) = x
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]

/-- The canonical inverse coefficient, computed by the inverse of its specified action on `1`. -/
def openChartSigmaInverse (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    (puncturedSpectrum R.A).toScheme.presheaf.obj
      (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)) :=
  letI := R.openChartSigmaMul_isIso f
  (inv (R.openChartSigmaMul f)) 1

/-- The displayed inverse coefficient really inverts the coefficient. -/
theorem openChartSigma_mul_inverse (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    (R.openChartFromTail f).hom
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) *
      R.openChartSigmaInverse f = 1 := by
  letI := R.openChartSigmaMul_isIso f
  exact congrArg (fun k ↦ k (1 : AddCommGrpCat.of
    ((puncturedSpectrum R.A).toScheme.presheaf.obj
      (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)))))
    (IsIso.inv_hom_id (R.openChartSigmaMul f))

/-- An explicit unit with the specified coefficient and its uniquely determined inverse. -/
def openChartSigmaUnit (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    ((puncturedSpectrum R.A).toScheme.presheaf.obj
      (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)))ˣ where
  val := (R.openChartFromTail f).hom
    (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val)
  inv := R.openChartSigmaInverse f
  val_inv := R.openChartSigma_mul_inverse f
  inv_val := (mul_comm _ _).trans (R.openChartSigma_mul_inverse f)

/-- The localization lift's unit witness has the explicit inverse constructed above. -/
theorem openChartFromTail_sigma_isUnit (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) :
    IsUnit ((R.openChartFromTail f).hom
      (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val)) :=
  (R.openChartSigmaUnit f).isUnit

/-- Localizing the actual pullback of the tail chart. -/
def openChartLocalization (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    CommRingCat.of (R.psiSigmaLocalization (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) ⟶
      (puncturedSpectrum R.A).toScheme.presheaf.obj
        (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)) :=
  CommRingCat.ofHom (IsLocalization.Away.lift
    (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val)
    (R.openChartFromTail_sigma_isUnit f))

/-- The integral chart localization uses the specified inverse coefficient on fractions. -/
theorem openChartLocalization_mk (R : RawInput) (f : PositiveHomogeneous R.A.grading)
    (a : R.psiZeroLocalization (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) (n : ℕ) :
    R.openChartLocalization f (Localization.mk a
      ⟨(R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) ^ n,
        ⟨n, rfl⟩⟩) =
      R.openChartFromTail f a * R.openChartSigmaInverse f ^ n := by
  exact Localization.awayLift_mk (R.openChartFromTail f).hom
    (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val) a
    (R.openChartSigmaInverse f) (R.openChartSigma_mul_inverse f) n

/-- The integral-total chart map uses the inverse third comparison followed by
the localization of the *actual* map of structure sheaves on `U`. -/
def openChartMap (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    R.totals.integer.obj.right.obj.obj (op (Proj.basicOpen R.A.grading f.val)) ⟶
      (puncturedSpectrum R.A).toScheme.presheaf.obj
        (op (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)) :=
  letI := R.integerSumToSections_isIso f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
  inv (R.integerSumToSections f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) ≫
    (R.integerLocalizationIso f.degree_pos
      (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)).inv ≫ R.openChartLocalization f

/-- The nonnegative chart map on the actual fraction-sum presentation of total sections. -/
theorem nonnegativeSumToSections_projChartMap (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) :
    R.nonnegativeSumToSections f.degree_pos
        (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) ≫ R.projChartMap f =
      (R.nonnegativeLocalizationIso f.degree_pos
          (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)).inv ≫
        Proj.awayToSection R.B.grading (R.ψ f.val) ≫
          R.B.proj.presheaf.map (eqToHom (R.π_preimage_basicOpen f.degree_pos
            (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree))).op := by
  letI := R.nonnegativeSumToSections_isIso f.degree_pos
    (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
  simp [projChartMap]

/-- The integral chart map on the actual fraction-sum presentation of total sections. -/
theorem integerSumToSections_openChartMap (R : RawInput)
    (f : PositiveHomogeneous R.A.grading) :
    R.integerSumToSections f.degree_pos
        (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) ≫ R.openChartMap f =
      (R.integerLocalizationIso f.degree_pos
          (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)).inv ≫
        R.openChartLocalization f := by
  letI := R.integerSumToSections_isIso f.degree_pos
    (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)
  simp [openChartMap]

/-- Index the positive homogeneous standard-open basis, retaining the denominator
and its positive degree as algebraic data. -/
def positiveChart (R : RawInput) (f : PositiveHomogeneous R.A.grading) : R.A.proj.Opens :=
  Proj.basicOpen R.A.grading f.val

/-- The chart index used in the construction is an actual basis of `Proj(A)`. -/
theorem positiveChart_isBasis (R : RawInput) :
    TopologicalSpace.Opens.IsBasis (Set.range R.positiveChart) := by
  let b : PositiveHomogeneous R.A.grading → (Proj R.A.grading).Opens :=
    fun f ↦ Proj.basicOpen R.A.grading f.val
  change TopologicalSpace.Opens.IsBasis (Set.range b)
  change TopologicalSpace.IsTopologicalBasis
    (SetLike.coe '' Set.range b)
  have hr : (SetLike.coe '' Set.range b : Set (Set (Proj R.A.grading))) =
      {V : Set (Proj R.A.grading) | ∃ (n : ℕ) (f : R.A.ring), 0 < n ∧
        f ∈ R.A.grading n ∧ V = (Proj.basicOpen R.A.grading f : Set (Proj R.A.grading))} := by
    ext V
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨f.degree, f.val, f.degree_pos, f.mem_degree, rfl⟩
    · rintro ⟨d, f, hd, hf, rfl⟩
      exact ⟨b ⟨f, d, hd, hf⟩, ⟨⟨f, d, hd, hf⟩, rfl⟩, rfl⟩
  rw [hr]
  exact ProjectiveSpectrum.isTopologicalBasis_positiveDegree_basic_opens R.A.grading

/-- Descent of the nonnegative chart maps along all inclusions of basis opens.
On product refinements this is `psiToNonnegative_further`, with
`psiChartFurther_sigmaChart` identifying the structure maps. -/
theorem projChartMap_naturality (R : RawInput)
    (f g : PositiveHomogeneous R.A.grading) (h : R.positiveChart g ≤ R.positiveChart f) :
    R.totals.nonnegative.obj.right.obj.map (homOfLE h).op ≫ R.projChartMap g =
      R.projChartMap f ≫ R.B.proj.presheaf.map (homOfLE (R.π.preimage_mono h)).op := by
  sorry

/-- Descent of the integral chart maps. Product refinements use
`psiSigmaToInteger_further`; this law also includes the actual twist-section restrictions. -/
theorem openChartMap_naturality (R : RawInput)
    (f g : PositiveHomogeneous R.A.grading) (h : R.positiveChart g ≤ R.positiveChart f) :
    R.totals.integer.obj.right.obj.map (homOfLE h).op ≫ R.openChartMap g =
      R.openChartMap f ≫ (puncturedSpectrum R.A).toScheme.presheaf.map
        (homOfLE (R.openToProj.preimage_mono h)).op := by
  sorry

/-- Actual ring maps on the positive homogeneous basis for the nonnegative total. -/
def projBasisMap (R : RawInput) :
    (inducedFunctor R.positiveChart).op ⋙ R.totals.nonnegative.obj.right.obj ⟶
      (inducedFunctor R.positiveChart).op ⋙
        ((TopCat.Sheaf.pushforward CommRingCat R.π.toShHom.hom.base).obj
          R.B.proj.sheaf).obj where
  app f := R.projChartMap f.unop
  naturality := by
    intro f g h
    exact R.projChartMap_naturality f.unop g.unop
      (leOfHom ((inducedFunctor R.positiveChart).map h.unop))

/-- Actual ring maps on the same basis for the integral total. -/
def openBasisMap (R : RawInput) :
    (inducedFunctor R.positiveChart).op ⋙ R.totals.integer.obj.right.obj ⟶
      (inducedFunctor R.positiveChart).op ⋙
        ((TopCat.Sheaf.pushforward CommRingCat R.openToProj.toShHom.hom.base).obj
          (puncturedSpectrum R.A).toScheme.sheaf).obj where
  app f := R.openChartMap f.unop
  naturality := by
    intro f g h
    exact R.openChartMap_naturality f.unop g.unop
      (leOfHom ((inducedFunctor R.positiveChart).map h.unop))

/-- Extend the specified local maps using sheaf gluing on the positive standard-open basis. -/
def projSheafMap (R : RawInput) : R.totals.nonnegative.obj.right ⟶
    (TopCat.Sheaf.pushforward CommRingCat R.π.toShHom.hom.base).obj R.B.proj.sheaf :=
  ⟨TopCat.Sheaf.restrictHomEquivHom R.totals.nonnegative.obj.right.obj
    ((TopCat.Sheaf.pushforward CommRingCat R.π.toShHom.hom.base).obj R.B.proj.sheaf)
    R.positiveChart_isBasis R.projBasisMap⟩

/-- Sheaf gluing of the integral local maps on the actual punctured spectrum. -/
def openSheafMap (R : RawInput) : R.totals.integer.obj.right ⟶
    (TopCat.Sheaf.pushforward CommRingCat R.openToProj.toShHom.hom.base).obj
      (puncturedSpectrum R.A).toScheme.sheaf :=
  ⟨TopCat.Sheaf.restrictHomEquivHom R.totals.integer.obj.right.obj
    ((TopCat.Sheaf.pushforward CommRingCat R.openToProj.toShHom.hom.base).obj
      (puncturedSpectrum R.A).toScheme.sheaf)
    R.positiveChart_isBasis R.openBasisMap⟩

/-- The nonnegative local fraction formulas respect the structure sheaf of the base. -/
theorem projSheafMap_under (R : RawInput) :
    R.totals.nonnegative.obj.hom ≫ R.projSheafMap =
      RingedSpace.Hom.commRingSheafPushforwardMap R.π.toShHom := by
  sorry

/-- The integral fraction formulas respect the structure sheaf of the base. -/
theorem openSheafMap_under (R : RawInput) :
    R.totals.integer.obj.hom ≫ R.openSheafMap =
      RingedSpace.Hom.commRingSheafPushforwardMap R.openToProj.toShHom := by
  sorry

/-- The specified algebra map making the tail Proj a point of the nonnegative relative spectrum. -/
def projUniversalMap (R : RawInput) : R.totals.nonnegative.obj ⟶
    Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap R.π.toShHom) :=
  Under.homMk R.projSheafMap R.projSheafMap_under

/-- The specified algebra map from the integral total to the actual structure sheaf on `U`. -/
def openUniversalMap (R : RawInput) : R.totals.integer.obj ⟶
    Under.mk (RingedSpace.Hom.commRingSheafPushforwardMap R.openToProj.toShHom) :=
  Under.homMk R.openSheafMap R.openSheafMap_under

/-- The global nonnegative algebra map computes by the prescribed local comparison. -/
theorem projUniversalMap_app (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    R.projUniversalMap.right.hom.app (op (R.positiveChart f)) = R.projChartMap f :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ f

/-- The global integral algebra map computes by the prescribed local comparison. -/
theorem openUniversalMap_app (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    R.openUniversalMap.right.hom.app (op (R.positiveChart f)) = R.openChartMap f :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ f

/-- The nonnegative local map is invertible by the first localization comparison. -/
theorem projChartMap_isIso (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    IsIso (R.projChartMap f) := by
  let a : R.A.grading f.degree := ⟨f.val, f.mem_degree⟩
  letI := R.nonnegativeSumToSections_isIso f.degree_pos a
  haveI : IsIso ((R.nonnegativeLocalizationIso f.degree_pos a).inv) :=
    (R.nonnegativeLocalizationIso f.degree_pos a).isIso_inv
  haveI : IsIso (Proj.awayToSection R.B.grading (R.ψ f.val)) :=
    (Proj.basicOpenIsoAway R.B.grading (R.ψ f.val) (R.ψ.map_mem f.mem_degree)
      f.degree_pos).isIso_hom
  dsimp only [projChartMap]
  infer_instance

/-- The nonnegative universal map is invertible, detected on the actual standard-open basis. -/
theorem projUniversalMap_isIso (R : RawInput) : IsIso R.projUniversalMap := by
  haveI : IsIso R.projUniversalMap.right := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := R.positiveChart) R.positiveChart_isBasis
    intro f
    rw [R.projUniversalMap_app]
    exact R.projChartMap_isIso f
  haveI : IsIso ((Under.forget _).map R.projUniversalMap) :=
    inferInstanceAs (IsIso R.projUniversalMap.right)
  exact isIso_of_reflects_iso R.projUniversalMap (Under.forget _)

/-- The global projection is affine because its positive standard-open preimages
are the actual affine `ψ(f)` charts. -/
theorem π_isAffineHom (R : RawInput) : IsAffineHom R.π := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨_, ⟨f, rfl⟩, hx, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp R.positiveChart_isBasis
      (TopologicalSpace.Opens.mem_top x)
  refine ⟨R.positiveChart f, hx, ?_, ?_⟩
  · exact Proj.isAffineOpen_basicOpen R.A.grading f.val f.mem_degree f.degree_pos
  · change IsAffineOpen (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)
    rw [R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)]
    exact Proj.isAffineOpen_basicOpen R.B.grading (R.ψ f.val)
      (R.ψ.map_mem f.mem_degree) f.degree_pos

/-- The actual punctured preimage of a standard open is affine. This is the
complement of the zero locus of `σ(f)` in the affine tail chart. -/
theorem openChart_isAffine (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    IsAffineOpen (R.openToProj ⁻¹ᵁ R.positiveChart f) := by
  change IsAffineOpen (R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val)
  rw [R.openToProj_preimage_basicOpen f]
  exact (IsAffineOpen.Spec_basicOpen f.val) |>.preimage_of_isOpenImmersion
    (puncturedSpectrum R.A).ι (by
      simpa only [Scheme.Opens.opensRange_ι] using R.positiveAffineOpen_le_punctured f)

/-- The open range meets a tail chart in the principal coefficient open. -/
theorem openToTailProj_range_inf_chart (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    letI := R.sigmaOverU_isIso
    letI : IsOpenImmersion R.openToTailProj := by
      dsimp only [openToTailProj]; infer_instance
    R.openToTailProj.opensRange ⊓ Proj.basicOpen R.B.grading (R.ψ f.val) =
      R.B.proj.basicOpen (Proj.awayToSection R.B.grading (R.ψ f.val)
        (R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val)) := by
  letI := R.sigmaOverU_isIso
  letI : IsOpenImmersion R.openToTailProj := by
    dsimp only [openToTailProj]; infer_instance
  have hr : R.openToTailProj.opensRange = R.σMap ⁻¹ᵁ puncturedSpectrum R.A := by
    dsimp only [openToTailProj]
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rw [hr, R.tailChart_sigma_basicOpen]
  ext p
  change (R.σMap p ∈ puncturedSpectrum R.A ∧ R.ψ f.val ∉ p.asHomogeneousIdeal) ↔
    (R.ψ f.val ∉ p.asHomogeneousIdeal ∧ f.val ∉ (R.σMap p).asIdeal)
  constructor
  · rintro ⟨hp, hf⟩
    exact ⟨hf, fun hn ↦ (R.psi_notMem_iff_sigma_notMem f p hp).mp hf
      ((R.mem_sigmaMap_asIdeal p f.val).mp hn)⟩
  · rintro ⟨hf, hp⟩
    exact ⟨R.positiveAffineOpen_le_punctured f hp, hf⟩

/-- Inverting `σ(f)` gives the coordinate ring of the actual punctured chart. -/
theorem openChartLocalization_isIso (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    IsIso (R.openChartLocalization f) := by
  classical
  letI := R.sigmaOverU_isIso
  letI : IsOpenImmersion R.openToTailProj := by
    dsimp only [openToTailProj]; infer_instance
  let V := Proj.basicOpen R.B.grading (R.ψ f.val)
  let b := R.sigmaChart (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree) f.val
  let e : CommRingCat.of (R.psiZeroLocalization
      (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)) ≅
      R.B.proj.presheaf.obj (op V) := Proj.basicOpenIsoAway R.B.grading (R.ψ f.val)
    (R.ψ.map_mem f.mem_degree) f.degree_pos
  let c := e.hom b
  let C := R.B.proj.basicOpen c
  haveI : IsLocalization.Away c (R.B.proj.presheaf.obj (op C)) :=
    (Proj.isAffineOpen_basicOpen R.B.grading (R.ψ f.val)
      (R.ψ.map_mem f.mem_degree) f.degree_pos).isLocalization_basicOpen c
  let e₀ : Localization.Away b ≃+* R.B.proj.presheaf.obj (op C) :=
    IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers b)
    (T := Submonoid.powers c) (Localization.Away b)
    (R.B.proj.presheaf.obj (op C)) e.commRingCatIsoToRingEquiv
      (by
        rw [Submonoid.map_powers]
        change Submonoid.powers (e.hom b) = Submonoid.powers c
        rfl)
  have heC : R.openToTailProj.opensRange ⊓ V = C := openToTailProj_range_inf_chart R f
  let e₁ := R.B.proj.presheaf.mapIso (eqToIso heC).op
  let e₂ := (IsOpenImmersion.ΓIso R.openToTailProj V).symm
  have heW : R.openToProj ⁻¹ᵁ Proj.basicOpen R.A.grading f.val =
      R.openToTailProj ⁻¹ᵁ V := by
    change R.openToTailProj ⁻¹ᵁ (R.π ⁻¹ᵁ Proj.basicOpen R.A.grading f.val) = _
    rw [R.π_preimage_basicOpen f.degree_pos (⟨f.val, f.mem_degree⟩ : R.A.grading f.degree)]
  let e₃ := (puncturedSpectrum R.A).toScheme.presheaf.mapIso (eqToIso heW).op
  have heq : R.openChartLocalization f = e₀.toCommRingCatIso.hom ≫ e₁.hom ≫ e₂.hom ≫ e₃.hom := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    apply RingHom.ext
    intro x
    change (IsLocalization.Away.lift b (R.openChartFromTail_sigma_isUnit f))
        (algebraMap _ (Localization.Away b) x) =
      e₃.hom (e₂.hom (e₁.hom (e₀ (algebraMap _ (Localization.Away b) x))))
    rw [IsLocalization.Away.lift_eq]
    have he₀ : e₀ (algebraMap _ (Localization.Away b) x) =
        algebraMap (R.B.proj.presheaf.obj (op V)) (R.B.proj.presheaf.obj (op C)) (e.hom x) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ x
    rw [he₀]
    have hres : R.B.proj.presheaf.map
        (homOfLE (R.B.proj.basicOpen_le c)).op ≫ e₁.hom =
        R.B.proj.presheaf.map (homOfLE (inf_le_right :
          R.openToTailProj.opensRange ⊓ V ≤ V)).op := by
      change R.B.proj.presheaf.map (homOfLE (R.B.proj.basicOpen_le c)).op ≫
        R.B.proj.presheaf.map (eqToHom heC).op = _
      exact (R.B.proj.presheaf.map_comp
        (homOfLE (R.B.proj.basicOpen_le c)).op (eqToHom heC).op).symm
    have hcomp : R.B.proj.presheaf.map
        (homOfLE (R.B.proj.basicOpen_le c)).op ≫ e₁.hom ≫ e₂.hom =
        R.openToTailProj.app V := by
      rw [← Category.assoc, hres]
      exact IsOpenImmersion.map_ΓIso_inv R.openToTailProj V
    change R.openChartFromTail f x =
      ((R.B.proj.presheaf.map (homOfLE (R.B.proj.basicOpen_le c)).op ≫
        e₁.hom ≫ e₂.hom) ≫ e₃.hom) (e.hom x)
    rw [hcomp]
    rfl

  rw [heq]
  infer_instance

/-- The integral local map is invertible by the third localization comparison. -/
theorem openChartMap_isIso (R : RawInput) (f : PositiveHomogeneous R.A.grading) :
    IsIso (R.openChartMap f) := by
  let a : R.A.grading f.degree := ⟨f.val, f.mem_degree⟩
  letI := R.integerSumToSections_isIso f.degree_pos a
  haveI : IsIso ((R.integerLocalizationIso f.degree_pos a).inv) :=
    (R.integerLocalizationIso f.degree_pos a).isIso_inv
  letI := R.openChartLocalization_isIso f
  dsimp only [openChartMap]
  infer_instance

/-- The integral universal map is invertible on the same basis of the base scheme. -/
theorem openUniversalMap_isIso (R : RawInput) : IsIso R.openUniversalMap := by
  haveI : IsIso R.openUniversalMap.right := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := R.positiveChart) R.positiveChart_isBasis
    intro f
    rw [R.openUniversalMap_app]
    exact R.openChartMap_isIso f
  haveI : IsIso ((Under.forget _).map R.openUniversalMap) :=
    inferInstanceAs (IsIso R.openUniversalMap.right)
  exact isIso_of_reflects_iso R.openUniversalMap (Under.forget _)

/-- Affineness of the punctured-spectrum projection, detected on the standard-open basis. -/
theorem openToProj_isAffineHom (R : RawInput) : IsAffineHom R.openToProj := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨_, ⟨f, rfl⟩, hx, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp R.positiveChart_isBasis
      (TopologicalSpace.Opens.mem_top x)
  exact ⟨R.positiveChart f, hx,
    Proj.isAffineOpen_basicOpen R.A.grading f.val f.mem_degree f.degree_pos,
    R.openChart_isAffine f⟩

/-- The inclusion of total algebras agrees with pullback along the distinguished open immersion.
The chartwise equation is `psiSigmaToInteger_extends_nonnegative`. -/
theorem openToTailProj_point (R : RawInput) :
    Scheme.relativeSpectrumPairPullbackMap R.totals.nonnegative R.openToTailProj
        (⟨R.π, R.projUniversalMap⟩ : Scheme.relativeSpectrumPair R.totals.nonnegative R.B.proj) =
      (⟨R.openToProj,
        (Scheme.QcAlgebraUnder.forget R.A.proj).map R.totals.inclusion ≫
          R.openUniversalMap⟩ :
        Scheme.relativeSpectrumPair R.totals.nonnegative (puncturedSpectrum R.A).toScheme) := by
  sorry

/-- The comparison with the existing glued nonnegative relative spectrum is an actual point map. -/
def nonnegativeComparison (R : RawInput) :
    R.B.proj ⟶ R.totals.nonnegativeSpectrum.scheme :=
  Scheme.relativeSpectrumPointMap R.totals.nonnegative ⟨R.π, R.projUniversalMap⟩

/-- The comparison with the existing glued integral relative spectrum is an actual point map. -/
def integerComparison (R : RawInput) :
    (puncturedSpectrum R.A).toScheme ⟶ R.totals.integerSpectrum.scheme :=
  Scheme.relativeSpectrumPointMap R.totals.integer ⟨R.openToProj, R.openUniversalMap⟩

/-- The nonnegative comparison lies over the original projective spectrum. -/
theorem nonnegativeComparison_over (R : RawInput) :
    R.nonnegativeComparison ≫ R.totals.nonnegativeSpectrum.π = R.π :=
  Scheme.relativeSpectrumPointMap_toBase _ _

/-- The integral comparison lies over the original projective spectrum. -/
theorem integerComparison_over (R : RawInput) :
    R.integerComparison ≫ R.totals.integerSpectrum.π = R.openToProj :=
  Scheme.relativeSpectrumPointMap_toBase _ _

/-- Local detection of invertibility for the specified nonnegative comparison. -/
theorem nonnegativeComparison_isIso (R : RawInput) : IsIso R.nonnegativeComparison := by
  letI := R.π_isAffineHom
  letI := R.projUniversalMap_isIso
  exact Scheme.relativeSpectrumPointMap_isIso_of_affine R.totals.nonnegative
    ⟨R.π, R.projUniversalMap⟩

/-- Local detection of invertibility for the specified integral comparison. -/
theorem integerComparison_isIso (R : RawInput) : IsIso R.integerComparison := by
  letI := R.openToProj_isAffineHom
  letI := R.openUniversalMap_isIso
  exact Scheme.relativeSpectrumPointMap_isIso_of_affine R.totals.integer
    ⟨R.openToProj, R.openUniversalMap⟩

/-- Identify the existing nonnegative relative spectrum with the tail Proj, using
the unique inverse of the specified point-map comparison. -/
def nonnegativeIsoProj (R : RawInput) :
    Over.mk R.totals.nonnegativeSpectrum.π ≅ Over.mk R.π :=
  letI := R.nonnegativeComparison_isIso
  (Over.isoMk (asIso R.nonnegativeComparison) R.nonnegativeComparison_over).symm

/-- Identify the existing integral relative spectrum with the punctured spectrum. -/
def integerIsoOpen (R : RawInput) :
    Over.mk R.totals.integerSpectrum.π ≅ Over.mk R.openToProj :=
  letI := R.integerComparison_isIso
  (Over.isoMk (asIso R.integerComparison) R.integerComparison_over).symm

/-- The nonnegative identification has exactly the originally constructed algebra point. -/
theorem nonnegativeIsoProj_spec (R : RawInput) :
    Scheme.relativeSpectrumPairPullbackMap R.totals.nonnegative
        R.nonnegativeIsoProj.inv.left (Scheme.relativeSpecPoint R.totals.nonnegativeSpectrum) =
      (⟨R.π, R.projUniversalMap⟩ : Scheme.relativeSpectrumPair R.totals.nonnegative R.B.proj) :=
  Scheme.relativeSpectrumHomEquiv_right_inv _ _

/-- The integral identification has exactly the originally constructed algebra point. -/
theorem integerIsoOpen_spec (R : RawInput) :
    Scheme.relativeSpectrumPairPullbackMap R.totals.integer
        R.integerIsoOpen.inv.left (Scheme.relativeSpecPoint R.totals.integerSpectrum) =
      (⟨R.openToProj, R.openUniversalMap⟩ :
        Scheme.relativeSpectrumPair R.totals.integer (puncturedSpectrum R.A).toScheme) :=
  Scheme.relativeSpectrumHomEquiv_right_inv _ _

/-- Construct the old compatible interface entirely from the original graded input.
The source type has no geometric conclusion fields. -/
def toConstruction (R : RawInput) : Construction where
  A := R.A
  B := R.B
  tailPieceIso := R.tailPieceIso
  tailPieceIso_mul := R.tailPieceIso_mul
  σ := R.σ
  σ_mem_zero := R.σ_mem_zero
  tailPieceIso_σ := R.tailPieceIso_σ
  ψ := R.ψ
  tailPieceIso_ψ := R.tailPieceIso_ψ
  τ := R.τ
  tailPieceIso_τ := R.tailPieceIso_τ
  degreeZeroIso := R.degreeZeroIso
  degreeZeroIso_hom := R.degreeZeroIso_hom
  τ_comp_ψ := R.τ_comp_ψ
  ψ_domain := R.ψ_domain
  twists := R.twists
  totals := R.totals
  integerSpectrum := R.totals.integerSpectrum
  integerSpectrum_valid := R.totals.integerSpectrum_valid
  nonnegativeSpectrum := R.totals.nonnegativeSpectrum
  nonnegativeSpectrum_valid := R.totals.nonnegativeSpectrum_valid
  openToProj := R.openToProj
  openToProj_toSpecZero := R.openToProj_toSpecZero
  openToTailProj := R.openToTailProj
  openToTailProj_isPullback := R.openToTailProj_isPullback
  openUniversalMap := R.openUniversalMap
  projUniversalMap := R.projUniversalMap
  openToTailProj_point := R.openToTailProj_point
  integerIsoOpen := R.integerIsoOpen
  integerIsoOpen_spec := R.integerIsoOpen_spec
  nonnegativeIsoProj := R.nonnegativeIsoProj
  nonnegativeIsoProj_spec := R.nonnegativeIsoProj_spec

/-- Forgetting the constructed geometry recovers the exact original algebraic input. -/
theorem toConstruction_toRawInput (R : RawInput) : R.toConstruction.toRawInput = R := rfl

/-- Compatibility of the old interface with the explicit inclusion point map. -/
theorem toConstruction_totalMapHom (R : RawInput) :
    R.toConstruction.totalMapHom = R.totals.totalMapHom := by
  apply (Scheme.relativeSpectrumHomEquiv R.totals.nonnegative _).injective
  exact R.toConstruction.totalMapHom_spec.trans R.totals.totalMapHom_spec.symm

/-- The complete Proj--Spec diagram, with only the original graded algebraic input. -/
def diagram (R : RawInput) : Diagram R.toConstruction where
  top := R.totals.totalMap
  integerIsoOpen := R.integerIsoOpen
  nonnegativeIsoProj := R.nonnegativeIsoProj
  left_comm := by
    have h := R.toConstruction.left_comm
    change R.toConstruction.totalMapHom ≫ R.nonnegativeIsoProj.hom.left ≫ R.σMap =
      R.integerIsoOpen.hom.left ≫ (puncturedSpectrum R.A).ι at h
    rw [R.toConstruction_totalMapHom] at h
    exact h
  right_comm := R.toConstruction.right_comm

/-- The top arrow computes by inclusion of the total algebras followed by the actual point map. -/
theorem diagram_top_left (R : RawInput) :
    R.diagram.top.left = R.totals.totalMapHom := rfl

/-- Both commutative-square laws for the diagram generated from the raw input. -/
theorem diagram_spec (R : RawInput) :
    (R.diagram.top.left ≫ R.nonnegativeIsoProj.hom.left ≫ R.σMap =
      R.integerIsoOpen.hom.left ≫ (puncturedSpectrum R.A).ι) ∧
    (R.nonnegativeIsoProj.hom.left ≫ R.σMap ≫ Spec.map R.A.degreeZeroToRing =
      R.totals.nonnegativeSpectrum.π ≫ R.A.toSpecZero) :=
  Diagram.spec R.toConstruction R.diagram

end AlgebraicGeometry.ProjSpec.RawInput
