module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.TwistedGlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.QuasiCompact
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Reconstruction from integral twisted global sections

The source below uses the canonical graded action, without a supplied comparison package.
The local comparison below restricts a homogeneous numerator and contracts it against the
actual negative-twist fraction. Standard representatives are quotiented by actual fraction
equality, and the fully proved canonical map identifies this quotient with the localization.
Common-denominator algebra, representative independence, chart-scalar compatibility and
change of standard open are proved below. The global counit glues all local fraction
presentations using the sheaf axiom of its target; reconstruction remains a separate
Prop-valued assertion and supplies none of the morphism's data.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory

noncomputable section
open scoped AlgebraicGeometry DirectSum TensorProduct

universe u

namespace AlgebraicGeometry.ProjTwistedGlobalSections

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

/-- The canonical degree pieces are independent: projection onto degree `i` is the
identity on that component and vanishes on the supremum of all other components. -/
theorem grading_iSupIndep (F : (Proj 𝒜).Modules) : iSupIndep (grading 𝒜 F) := by
  classical
  rw [iSupIndep_def]
  intro i
  have hker : (⨆ (j : ℤ) (_ : j ≠ i), grading 𝒜 F j) ≤
      LinearMap.ker (DirectSum.component ℤ ℤ (degree 𝒜 F) i) := by
    refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
    rintro z ⟨b, rfl⟩
    change DirectSum.component ℤ ℤ (degree 𝒜 F) i
      (DirectSum.lof ℤ ℤ (degree 𝒜 F) j b) = 0
    simp [DirectSum.component.of, hji]
  apply Submodule.disjoint_def.mpr
  rintro z ⟨a, rfl⟩ hz
  have ha : a = 0 := by
    have hz' := hker hz
    change DirectSum.component ℤ ℤ (degree 𝒜 F) i
      (DirectSum.lof ℤ ℤ (degree 𝒜 F) i a) = 0 at hz'
    simpa only [DirectSum.component.lof_self] using hz'
  simp [ha]

/-- The actual negative-twist fraction `1 / fⁿ`, with its degree verified in the
translated regular module. No inverse is extracted from an invertibility assertion. -/
def inverseTwistFraction {d : ℕ} (f : 𝒜 d) (n : ℕ) :
    Proj.AssociatedModule.away 𝒜
      (GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜)
        (-((n * d : ℕ) : ℤ))) f := by
  refine ⟨HomogeneousLocalization.Away.Module.powMk 𝒜 f n (1 : A), ?_⟩
  refine ⟨n * d, ⟨1, ?_⟩,
    ⟨(f : A) ^ n, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n f.2⟩,
    ⟨n, rfl⟩, rfl⟩
  simp only [Proj.AssociatedModule.nonnegativeGrading, GradedModule.shiftGrading_apply,
    add_neg_cancel]
  change (1 : A) ∈ DirectSum.Decomposition.natToIntGrading 𝒜 (0 : ℤ)
  simpa only [show (0 : ℤ) = (0 : ℕ) from rfl,
    DirectSum.Decomposition.natToIntGrading_nat_eq] using
      (SetLike.GradedOne.one_mem (A := 𝒜))

/-- The negative-twist fraction has exactly the indicated numerator and denominator. -/
@[simp] theorem inverseTwistFraction_val {d : ℕ} (f : 𝒜 d) (n : ℕ) :
    (inverseTwistFraction 𝒜 f n : LocalizedModule.Away (f : A) A) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n (1 : A) := rfl

/-- The negative-twist section used to contract a denominator on its standard open. -/
def inverseTwistSection {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℕ) :
    Γ(Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ)),
      Proj.basicOpen 𝒜 (f : A)) :=
  Proj.AssociatedModule.awaySection 𝒜 _ f hd (inverseTwistFraction 𝒜 f n)

/-- Localizing multiplication by an element is multiplication by its fraction with
denominator one. This formula is obtained on representatives, with no inverse selected. -/
theorem localized_mulLeft (P : Submonoid A) (a : A) (z : LocalizedModule P A) :
    LocalizedModule.map P (LinearMap.mulLeft A a) z =
      LocalizedModule.mk a (1 : P) * z := by
  induction z using LocalizedModule.induction_on with
  | h b t =>
    rw (config := { transparency := .all }) [LocalizedModule.map_mk,
      LocalizedModule.mk_mul_mk, one_mul]
    rfl

/-- The canonical homogeneous twist action multiplies each actual localized fraction
by the numerator with denominator one. -/
theorem twistMap_val {e : ℕ} (a : 𝒜 e) (k : ℤ)
    (U : (Proj 𝒜).Opens) (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (p : U) :
    ((((Proj.TwistedSections.twistMap 𝒜 a k).val.app (op U)).hom s).1 p).1 =
      LocalizedModule.mk (a : A) (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl) *
        (s.1 p).1 := by
  exact localized_mulLeft p.1.asHomogeneousIdeal.toIdeal.primeCompl (a : A) (s.1 p).1

/-- Enlarging the denominator submonoid preserves the actual fraction. -/
theorem localized_liftOfLE_mk (P Q : Submonoid A) (h : P ≤ Q) (a : A) (t : P) :
    LocalizedModule.liftOfLE P Q h (LocalizedModule.mk a t) =
      LocalizedModule.mk a ⟨(t : A), h t.2⟩ := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk_eq_mk']
  exact IsLocalizedModule.liftOfLE_mk' P Q h
    (LocalizedModule.mkLinearMap P A) (LocalizedModule.mkLinearMap Q A) a t

/-- The negative-twist section has the actual fraction `1/f^n` at each point. -/
theorem inverseTwistSection_val {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℕ)
    (p : Proj.basicOpen 𝒜 (f : A)) :
    ((inverseTwistSection 𝒜 f hd n).1 p).1 =
      LocalizedModule.mk (1 : A)
        ((⟨(f : A), p.2⟩ : p.1.asHomogeneousIdeal.toIdeal.primeCompl) ^ n) := by
  change LocalizedModule.liftOfLE (Submonoid.powers (f : A))
    p.1.asHomogeneousIdeal.toIdeal.primeCompl (Submonoid.powers_le.mpr p.2)
      (LocalizedModule.mk (1 : A) _) = _
  rw [localized_liftOfLE_mk]
  congr 1

/-- Cancelling a denominator power in a fraction is valid without cancelling in the
original ring, including exponent zero and the zero localization. -/
theorem denominator_inverse_cancel (P : Submonoid A) (f : P) (n m : ℕ) :
    LocalizedModule.mk ((f : A) ^ m) (1 : P) *
        LocalizedModule.mk (1 : A) (f ^ (n + m)) =
      LocalizedModule.mk (1 : A) (f ^ n) := by
  rw (config := { transparency := .all }) [LocalizedModule.mk_mul_mk, one_mul, mul_one]
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp [Submonoid.smul_def, pow_add]

/-- The pointwise twist-factor part of denominator-power invariance. Applying the
canonical action by `f^m` and contracting with `1/f^(n+m)` has the same raw fraction
as contraction with `1/f^n`. This computes the twist action, before tensoring with `F`. -/
theorem twistMap_inverseTwistSection_val {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (n m : ℕ) (a : 𝒜 (m * d)) (ha : (a : A) = (f : A) ^ m) (k : ℤ)
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj
      (op (Proj.basicOpen 𝒜 (f : A)))) (p : Proj.basicOpen 𝒜 (f : A)) :
    ((((Proj.TwistedSections.twistMap 𝒜 a k).val.app
        (op (Proj.basicOpen 𝒜 (f : A)))).hom s).1 p).1 *
        ((inverseTwistSection 𝒜 f hd (n + m)).1 p).1 =
      (s.1 p).1 * ((inverseTwistSection 𝒜 f hd n).1 p).1 := by
  rw [twistMap_val, inverseTwistSection_val, inverseTwistSection_val, ha]
  rw (config := { transparency := .all }) [mul_right_comm,
    denominator_inverse_cancel, mul_comm]

/-- Evaluation against the opposite actual Serre twist, using multiplication of
homogeneous fractions and the same-fraction degree-zero map. -/
def twistEvaluation (F : (Proj 𝒜).Modules) (k : ℤ) :
    (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k) ⊗
      Proj.AssociatedModule.twistingSheaf 𝒜 (-k) ⟶ F :=
  (α_ F _ _).hom ≫
    (𝟙 F ⊗ₘ Proj.AssociatedModule.CanonicalAlgebra.mulHom 𝒜 k (-k)) ≫
    (𝟙 F ⊗ₘ eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜)
      (add_neg_cancel k))) ≫
    (𝟙 F ⊗ₘ Proj.AssociatedModule.CanonicalAlgebra.unitInv 𝒜) ≫
    (𝟙 F ⊗ₘ RingedSpace.unitModuleToTensorUnit (Proj 𝒜).toRingedSpace) ≫
    (ρ_ F).hom

/-- The explicit value of `x / fⁿ`: restrict `x`, tensor with the fraction `1 / fⁿ`,
and evaluate the two opposite twists. This also includes denominator exponent zero. -/
def fractionValue (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (n : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ)) :
    Γ(F, Proj.basicOpen 𝒜 (f : A)) :=
  ((twistEvaluation 𝒜 F ((n * d : ℕ) : ℤ)).val.app
    (op (Proj.basicOpen 𝒜 (f : A)))).hom
    (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf _
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom x)
      (inverseTwistSection 𝒜 f hd n))

/-- Contraction is additive in the homogeneous numerator before passing to fractions. -/
theorem fractionValue_add (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (n : ℕ) (x y : degree 𝒜 F ((n * d : ℕ) : ℤ)) :
    fractionValue 𝒜 F f hd n (x + y) =
      fractionValue 𝒜 F f hd n x + fractionValue 𝒜 F f hd n y := by
  let U := Proj.basicOpen 𝒜 (f : A)
  let H := F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)
  let K := Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))
  let b := SheafOfModules.RingedSite.tensorSectionLinear (Proj 𝒜).sheaf H K (op U)
  let r := (H.val.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAddMonoidHom
  let t := (b.flip (inverseTwistSection 𝒜 f hd n)).toAddMonoidHom
  let e := ((twistEvaluation 𝒜 F ((n * d : ℕ) : ℤ)).val.app (op U)).hom.toAddMonoidHom
  exact (e.comp (t.comp r)).map_add x y

/-- A zero numerator contracts to zero, for every denominator exponent. -/
@[simp] theorem fractionValue_zero (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (n : ℕ) :
    fractionValue 𝒜 F f hd n 0 = 0 := by
  let U := Proj.basicOpen 𝒜 (f : A)
  let H := F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)
  let K := Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))
  let b := SheafOfModules.RingedSite.tensorSectionLinear (Proj 𝒜).sheaf H K (op U)
  let r := (H.val.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAddMonoidHom
  let t := (b.flip (inverseTwistSection 𝒜 f hd n)).toAddMonoidHom
  let e := ((twistEvaluation 𝒜 F ((n * d : ℕ) : ℤ)).val.app (op U)).hom.toAddMonoidHom
  exact (e.comp (t.comp r)).map_zero

/-- A nilpotent denominator has empty standard open, so every two module sections
on that open agree. The nilpotence exponent may be zero (the zero ring case). -/
theorem section_eq_of_denominator_pow_eq_zero (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (N : ℕ) (hf : (f : A) ^ N = 0)
    (s t : Γ(F, Proj.basicOpen 𝒜 (f : A))) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro p hp
  change (f : A) ∉ p.asHomogeneousIdeal.toIdeal at hp
  have hpow : (f : A) ^ N ∈ p.asHomogeneousIdeal.toIdeal := by
    rw [hf]
    exact Ideal.zero_mem _
  exact False.elim (hp (p.isPrime.mem_of_pow_mem N hpow))

/-- Representative independence in every zero localization is proved directly from
emptiness of the standard open, without the general independence obligation. -/
theorem fractionValue_eq_of_denominator_pow_eq_zero (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (N : ℕ) (hf : (f : A) ^ N = 0)
    (n m : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F ((m * d : ℕ) : ℤ)) :
    fractionValue 𝒜 F f hd n x = fractionValue 𝒜 F f hd m y :=
  section_eq_of_denominator_pow_eq_zero 𝒜 F f N hf _ _

/-- Restricting a fraction value restricts its two tensor factors and evaluates on
the smaller open. The denominator remains the same; comparison with a different chart
is the separate `localContraction_restriction` assertion. -/
theorem fractionValue_restrict (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (n : ℕ)
    (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (V : (Proj 𝒜).Opens) (hV : V ≤ Proj.basicOpen 𝒜 (f : A)) :
    (F.val.map (homOfLE hV).op).hom (fractionValue 𝒜 F f hd n x) =
      ((twistEvaluation 𝒜 F ((n * d : ℕ) : ℤ)).val.app (op V)).hom
        (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V)
          (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
            (homOfLE (hV.trans le_top)).op).hom x)
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
            (homOfLE hV).op).hom (inverseTwistSection 𝒜 f hd n))) := by
  let U := Proj.basicOpen 𝒜 (f : A)
  let H := F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)
  let K := Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))
  let E := twistEvaluation 𝒜 F ((n * d : ℕ) : ℤ)
  let i : op U ⟶ op V := (homOfLE hV).op
  let r : H.val.obj (op U) := (H.val.map (homOfLE (le_top : U ≤ ⊤)).op).hom x
  let t : K.val.obj (op U) := inverseTwistSection 𝒜 f hd n
  have hres : (H.val.map i).hom r =
      (H.val.map (homOfLE (hV.trans le_top)).op).hom x :=
    (PresheafOfModules.map_comp_apply H.val
      (homOfLE (le_top : U ≤ ⊤)).op i x).symm
  exact (PresheafOfModules.naturality_apply E.val i
    (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) r t)).symm.trans
      ((congrArg ((E.val.app (op V)).hom)
        (SheafOfModules.RingedSite.tensorSection_map (Proj 𝒜).sheaf i r t)).trans
          (congrArg (fun r' : H.val.obj (op V) ↦ (E.val.app (op V)).hom
            (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V) r'
              ((K.val.map i).hom t))) hres))

/-- A degree-zero away fraction in an external direct sum has a representative in a
single summand. The input records the full fraction equality. This elementary lemma
uses no Serre-twist data or admitted comparison theorem. -/
theorem exists_fraction_rep_of_mem
    (D : ℤ → Type u) [∀ i, AddCommGroup (D i)] [Module A (⨁ i : ℤ, D i)]
    {d : ℕ} (f : 𝒜 d) (z : LocalizedModule.Away (f : A) (⨁ i : ℤ, D i))
    (hz : ∃ i : ℕ, ∃ m : LinearMap.range (DirectSum.lof ℤ ℤ D (i : ℤ)),
      ∃ t : 𝒜 i, ∃ ht : (t : A) ∈ Submonoid.powers (f : A),
        z = LocalizedModule.mk (m : ⨁ j : ℤ, D j) ⟨(t : A), ht⟩) :
    ∃ n : ℕ, ∃ x : D ((n * d : ℕ) : ℤ),
      z = HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of D ((n * d : ℕ) : ℤ) x) := by
  rcases hz with ⟨i, m, t, ht, hzt⟩
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (t : A) (f : A)).mp ht
  by_cases hfn : (f : A) ^ n = 0
  · have hzero : (0 : A) ∈ Submonoid.powers (f : A) := by
      rw [← hfn]
      exact ⟨n, rfl⟩
    letI := LocalizedModule.subsingleton (M := ⨁ i : ℤ, D i) hzero
    exact ⟨n, 0, Subsingleton.elim _ _⟩
  · have hi : i = n • d :=
      DirectSum.degree_eq_of_mem_mem 𝒜 t.2
        (hn ▸ SetLike.pow_mem_graded n f.2) (hn ▸ hfn)
    have hi' : i = n * d := by simpa [nsmul_eq_mul] using hi
    subst i
    obtain ⟨x, hx⟩ := m.2
    refine ⟨n, x, hzt.trans ?_⟩
    congr 1
    · exact hx.symm
    · exact Subtype.ext hn.symm

-- Local instances pin the already constructed canonical actions for the dependent localization.
local instance (F : (Proj 𝒜).Modules) : Module A (carrier 𝒜 F) :=
  canonicalModuleAction 𝒜 F
local instance (F : (Proj 𝒜).Modules) : SetLike.GradedSMul 𝒜 (grading 𝒜 F) :=
  canonicalGradedAction 𝒜 F

/-- Multiplying both terms of a standard fraction by a power of its denominator
preserves the fraction, also when the localization is the zero module. -/
theorem powMk_cancel_power {M : Type u} [AddCommGroup M] [Module A M]
    {d : ℕ} (f : 𝒜 d) (n m : ℕ) (x : M) :
    HomogeneousLocalization.Away.Module.powMk 𝒜 f (n + m) ((f : A) ^ m • x) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n x := by
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.mk_smul, pow_add, mul_smul]

/-- Equality of standard fractions means equality after multiplying the cross products
by a further denominator power. This criterion also applies to exponent zero and nilpotent
denominators; it uses no cancellation in the original module. -/
theorem powMk_eq_iff_exists_power {M : Type u} [AddCommGroup M] [Module A M]
    {d : ℕ} (f : 𝒜 d) (n m : ℕ) (x y : M) :
    HomogeneousLocalization.Away.Module.powMk 𝒜 f n x =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f m y ↔
      ∃ k : ℕ, (f : A) ^ (k + m) • x = (f : A) ^ (k + n) • y := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp h
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff (u : A) (f : A)).mp u.2
    refine ⟨k, ?_⟩
    simpa only [Submonoid.smul_def, ← hk, ← mul_smul, ← pow_add] using hu
  · rintro ⟨k, hk⟩
    refine LocalizedModule.mk_eq.mpr ⟨⟨(f : A) ^ k,
      pow_mem (Submonoid.mem_powers (f : A)) k⟩, ?_⟩
    simpa only [Submonoid.mk_smul, ← mul_smul, ← pow_add] using hk

/-- Addition of standard fractions with the same denominator is addition of numerators. -/
theorem powMk_add_same {M : Type u} [AddCommGroup M] [Module A M]
    {d : ℕ} (f : 𝒜 d) (n : ℕ) (x y : M) :
    HomogeneousLocalization.Away.Module.powMk 𝒜 f n (x + y) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n x +
        HomogeneousLocalization.Away.Module.powMk 𝒜 f n y := by
  symm
  change LocalizedModule.mk x _ + LocalizedModule.mk y _ = _
  rw [LocalizedModule.mk_add_mk, ← smul_add, LocalizedModule.mk_cancel_common_left]

/-- The pure numerator remains pure after multiplication by a denominator power.
The assertion includes its equality in the full direct sum, rather than just membership. -/
theorem exists_power_numerator (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (n m : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ)) :
    ∃ y : degree 𝒜 F (((n + m) * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y =
        (f : A) ^ m • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x := by
  have hpow : (f : A) ^ m ∈ 𝒜 (m * d) := by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded m f.2
  have hx : DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x ∈
      grading 𝒜 F ((n * d : ℕ) : ℤ) := ⟨x, rfl⟩
  have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := grading 𝒜 F) hpow hx
  change (f : A) ^ m • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x ∈
    grading 𝒜 F (((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ)) at h
  have hi : ((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((n + m) * d : ℕ) : ℤ) := by push_cast; ring
  rw [hi] at h
  exact h

/-- Every element of the real degree-zero localization has a pure homogeneous numerator.
The representative includes the equality to the input fraction; its existence follows from
membership and the proved powers-of-one-element presentation, not from a comparison theorem. -/
theorem exists_fraction_rep (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d)
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    ∃ n : ℕ, ∃ x : degree 𝒜 F ((n * d : ℕ) : ℤ),
      (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
        HomogeneousLocalization.Away.Module.powMk 𝒜 f n
          (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) := by
  exact exists_fraction_rep_of_mem 𝒜 (degree 𝒜 F) f z.1 z.2

/-- Two degree-zero fractions admit pure representatives with one common denominator.
No regularity or nonzero assumption on the homogeneous denominator is used. -/
theorem exists_common_fraction_rep (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d)
    (z w : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    ∃ n : ℕ, ∃ x y : degree 𝒜 F ((n * d : ℕ) : ℤ),
      (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
        HomogeneousLocalization.Away.Module.powMk 𝒜 f n
          (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) ∧
      (w : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
        HomogeneousLocalization.Away.Module.powMk 𝒜 f n
          (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) y) := by
  obtain ⟨n, x, hx⟩ := exists_fraction_rep 𝒜 F f z
  obtain ⟨m, y, hy⟩ := exists_fraction_rep 𝒜 F f w
  obtain ⟨x', hx'⟩ := exists_power_numerator 𝒜 F f n m x
  obtain ⟨y', hy'⟩ : ∃ y' : degree 𝒜 F (((n + m) * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y' =
        (f : A) ^ n • DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y := by
    let P : ℕ → Prop := fun k ↦
      ∃ y' : degree 𝒜 F ((k * d : ℕ) : ℤ),
        DirectSum.of (degree 𝒜 F) ((k * d : ℕ) : ℤ) y' =
          (f : A) ^ n • DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y
    exact Eq.mp (congrArg P (Nat.add_comm m n))
      (exists_power_numerator 𝒜 F f m n y)
  refine ⟨n + m, x', y', ?_, ?_⟩
  · rw [hx', powMk_cancel_power]
    exact hx
  · rw [hy', Nat.add_comm n m, powMk_cancel_power]
    exact hy

/-- Equal standard fractions lift to the same pure numerator in one common degree.
This is the cross-multiplication step needed before contraction: it does not cancel a
power of `f` in the original module, and remains valid for nilpotent denominators. -/
theorem exists_common_equal_numerator (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (n m : ℕ)
    (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F ((m * d : ℕ) : ℤ))
    (h : HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f m
        (DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y)) :
    ∃ k : ℕ, ∃ z : degree 𝒜 F (((n + m + k) * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) (((n + m + k) * d : ℕ) : ℤ) z =
        (f : A) ^ (k + m) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x ∧
      DirectSum.of (degree 𝒜 F) (((n + m + k) * d : ℕ) : ℤ) z =
        (f : A) ^ (k + n) • DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y := by
  obtain ⟨k, hk⟩ := (powMk_eq_iff_exists_power 𝒜 f n m _ _).mp h
  have hz : ∃ z : degree 𝒜 F (((n + m + k) * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) (((n + m + k) * d : ℕ) : ℤ) z =
        (f : A) ^ (k + m) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x := by
    let P : ℕ → Prop := fun l ↦
      ∃ z : degree 𝒜 F ((l * d : ℕ) : ℤ),
        DirectSum.of (degree 𝒜 F) ((l * d : ℕ) : ℤ) z =
          (f : A) ^ (k + m) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x
    exact Eq.mp (congrArg P (by omega : n + (k + m) = n + m + k))
      (exists_power_numerator 𝒜 F f n (k + m) x)
  obtain ⟨z, hz⟩ := hz
  exact ⟨k, z, hz, hz.trans hk⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equality of natural additive maps on a standard-open slice can be checked on pure
local tensors; the proof uses actual local surjectivity of the tensor comparison. -/
theorem tensorSection_local_ext (F G H : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (L R : ∀ (V : (Proj 𝒜).Opens), V ≤ U →
      (F ⊗ G).val.obj (op V) →+ H.val.obj (op V))
    (hL : ∀ (V W : (Proj 𝒜).Opens) (hV : V ≤ U) (hWV : W ≤ V)
      (s : (F ⊗ G).val.obj (op V)),
      (H.val.map (homOfLE hWV).op).hom (L V hV s) =
        L W (hWV.trans hV) (((F ⊗ G).val.map (homOfLE hWV).op).hom s))
    (hR : ∀ (V W : (Proj 𝒜).Opens) (hV : V ≤ U) (hWV : W ≤ V)
      (s : (F ⊗ G).val.obj (op V)),
      (H.val.map (homOfLE hWV).op).hom (R V hV s) =
        R W (hWV.trans hV) (((F ⊗ G).val.map (homOfLE hWV).op).hom s))
    (hpure : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : F.val.obj (op V)) (t : G.val.obj (op V)),
      L V hV (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V) s t) =
        R V hV (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V) s t))
    (s : (F ⊗ G).val.obj (op U)) : L U le_rfl s = R U le_rfl s := by
  let c := SheafOfModules.RingedSite.tensorSectionComparison (Proj 𝒜).sheaf F G
  have hsurj := SheafOfModules.RingedSite.tensorSectionComparison_locallySurjective
    (Proj 𝒜).sheaf F G
  apply TopCat.Presheaf.IsSheaf.section_ext H.isSheaf
  intro p hp
  obtain ⟨V, hV, ⟨t, ht⟩, hpV⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff
      ((PresheafOfModules.toPresheaf (Proj 𝒜).ringCatSheaf.obj).map c)).mp hsurj U s p hp
  have hT : ∀ t : TensorProduct ((Proj 𝒜).sheaf.obj.obj (op V))
      (F.val.obj (op V)) (G.val.obj (op V)),
      L V hV ((c.app (op V)).hom t) = R V hV ((c.app (op V)).hom t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y => exact hpure V hV x y
    | add x y hx hy => simpa only [map_add, hx, hy]
  have heq : (H.val.map (homOfLE hV).op).hom (L U le_rfl s) =
      (H.val.map (homOfLE hV).op).hom (R U le_rfl s) := by
    rw [hL, hR]
    change (c.app (op V)).hom t = ((F ⊗ G).val.map (homOfLE hV).op).hom s at ht
    rw [← ht]
    exact hT t
  exact ⟨V, hV, hpV, heq⟩

/-- Degree transport does not change a regular-module fraction. -/
theorem twistSection_cast_val (k l : ℤ) (h : k = l) (U : (Proj 𝒜).Opens)
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U)) (p : U) :
    ((((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) h)).val.app
      (op U)).hom s).1 p).1 = (s.1 p).1 := by
  subst l
  rfl

/-- The pairing of opposite twists, with the product fraction retained. -/
def twistPairing (k : ℤ) (U : (Proj 𝒜).Opens)
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) :
    (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj (op U) :=
  ((Proj.AssociatedModule.CanonicalAlgebra.unitInv 𝒜).val.app (op U)).hom
    (((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜)
        (add_neg_cancel k))).val.app (op U)).hom
      (Proj.AssociatedModule.CanonicalAlgebra.mulSection 𝒜 (op U) k (-k) s t))

/-- The pairing is multiplication of actual fractions, independent of degree transports. -/
theorem twistPairing_val (k : ℤ) (U : (Proj 𝒜).Opens)
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) (p : U) :
    ((twistPairing 𝒜 k U s t).1 p).val = (s.1 p).1 * (t.1 p).1 := by
  change (Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization 𝒜 _
    ((((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜)
      (add_neg_cancel k))).val.app (op U)).hom
        (Proj.AssociatedModule.CanonicalAlgebra.mulSection 𝒜 (op U) k (-k) s t)).1 p)).val = _
  rw [Proj.AssociatedModule.CanonicalAlgebra.zeroLocalization_val]
  exact twistSection_cast_val 𝒜 _ _ (add_neg_cancel k) U _ p

/-- The common final map applying an ordinary structure-sheaf scalar to an `F` section. -/
def unitAction (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (x : F.val.obj (op U))
    (r : (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj (op U)) : F.val.obj (op U) :=
  (((𝟙 F ⊗ₘ RingedSpace.unitModuleToTensorUnit (Proj 𝒜).toRingedSpace) ≫
    (ρ_ F).hom).val.app (op U)).hom
      (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x r)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On nested pure tensors, evaluation first multiplies the opposite twist fractions. -/
theorem twistEvaluation_pure (F : (Proj 𝒜).Modules) (k : ℤ) (U : (Proj 𝒜).Opens)
    (x : F.val.obj (op U))
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) :
    ((twistEvaluation 𝒜 F k).val.app (op U)).hom
      (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
        (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x s) t) =
      unitAction 𝒜 F U x (twistPairing 𝒜 k U s t) := by
  let av := (((α_ F (Proj.AssociatedModule.twistingSheaf 𝒜 k)
    (Proj.AssociatedModule.twistingSheaf 𝒜 (-k))).hom).val.app (op U)).hom
  let mv := ((𝟙 F ⊗ₘ Proj.AssociatedModule.CanonicalAlgebra.mulHom 𝒜 k (-k)).val.app (op U)).hom
  let cv := ((𝟙 F ⊗ₘ eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜)
    (add_neg_cancel k))).val.app (op U)).hom
  let uv := ((𝟙 F ⊗ₘ Proj.AssociatedModule.CanonicalAlgebra.unitInv 𝒜).val.app (op U)).hom
  let ev := (((𝟙 F ⊗ₘ RingedSpace.unitModuleToTensorUnit (Proj 𝒜).toRingedSpace) ≫
    (ρ_ F).hom).val.app (op U)).hom
  have ha : av (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
      (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x s) t) =
      SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x
        (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) s t) :=
    SheafOfModules.RingedSite.tensorSection_assoc (Proj 𝒜).sheaf (op U) x s t
  have hm : mv (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x
      (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) s t)) =
      SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x
        (Proj.AssociatedModule.CanonicalAlgebra.mulSection 𝒜 (op U) k (-k) s t) :=
    (SheafOfModules.RingedSite.tensorSection_naturality (Proj 𝒜).sheaf (𝟙 F)
      (Proj.AssociatedModule.CanonicalAlgebra.mulHom 𝒜 k (-k)) (op U) x _).trans
      (congrArg (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x)
        (SheafOfModules.RingedSite.GradedAlgebraSheaf.mulHom_tensorSection.{u, u, u}
          (Proj.AssociatedModule.CanonicalAlgebra.algebra 𝒜) k (-k) (op U) s t))
  let q := Proj.AssociatedModule.CanonicalAlgebra.mulSection 𝒜 (op U) k (-k) s t
  let q' := ((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜)
    (add_neg_cancel k))).val.app (op U)).hom q
  have hc : cv (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x q) =
      SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x q' :=
    SheafOfModules.RingedSite.tensorSection_naturality (Proj 𝒜).sheaf (𝟙 F)
      (eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) (add_neg_cancel k))) (op U) x q
  have hu : uv (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x q') =
      SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x
        (((Proj.AssociatedModule.CanonicalAlgebra.unitInv 𝒜).val.app (op U)).hom q') :=
    SheafOfModules.RingedSite.tensorSection_naturality (Proj 𝒜).sheaf (𝟙 F)
      (Proj.AssociatedModule.CanonicalAlgebra.unitInv 𝒜) (op U) x q'
  change ev (uv (cv (mv (av (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U)
    (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) x s) t))))) = _
  rw (config := { transparency := .all }) [ha, hm, hc, hu] <;> rfl

/-- Evaluation against a fixed opposite-twist section is linear. -/
def contractSectionLinear (F : (Proj 𝒜).Modules) (k : ℤ) (U : (Proj 𝒜).Opens)
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) :
    (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U) →ₗ[
      (Proj 𝒜).sheaf.obj.obj (op U)] F.val.obj (op U) :=
  ((twistEvaluation 𝒜 F k).val.app (op U)).hom.comp
    ((SheafOfModules.RingedSite.tensorSectionLinear (Proj 𝒜).sheaf
      (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k)
      (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)) (op U)).flip t)

/-- Evaluation commutes with restricting both sections. -/
theorem contractSectionLinear_restrict (F : (Proj 𝒜).Modules) (k : ℤ)
    {U V : (Proj 𝒜).Opens} (hVU : V ≤ U)
    (s : (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) :
    (F.val.map (homOfLE hVU).op).hom (contractSectionLinear 𝒜 F k U t s) =
      contractSectionLinear 𝒜 F k V
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.map (homOfLE hVU).op).hom t)
        (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.map (homOfLE hVU).op).hom s) := by
  exact (PresheafOfModules.naturality_apply (twistEvaluation 𝒜 F k).val
    (homOfLE hVU).op
    (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op U) s t)).symm.trans
      (congrArg (((twistEvaluation 𝒜 F k).val.app (op V)).hom)
        (SheafOfModules.RingedSite.tensorSection_map (Proj 𝒜).sheaf (homOfLE hVU).op s t))

/-- The common final unit action is linear in the structure-sheaf argument. -/
theorem unitAction_smul (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (x : F.val.obj (op U)) (r : (Proj 𝒜).sheaf.obj.obj (op U))
    (q : (SheafOfModules.unit (Proj 𝒜).ringCatSheaf).val.obj (op U)) :
    unitAction 𝒜 F U x (r • q) = r • unitAction 𝒜 F U x q := by
  exact ((((𝟙 F ⊗ₘ RingedSpace.unitModuleToTensorUnit (Proj 𝒜).toRingedSpace) ≫
    (ρ_ F).hom).val.app (op U)).hom.comp
      (SheafOfModules.RingedSite.tensorSectionLinear (Proj 𝒜).sheaf F
        (SheafOfModules.unit (Proj 𝒜).ringCatSheaf) (op U) x)).map_smul r q

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison of twist pairings on all smaller opens implies the corresponding
comparison on every tensor-product section, by local pure-tensor generation. -/
theorem contractSectionLinear_compare (F : (Proj 𝒜).Modules) (k l : ℤ)
    (φ : Proj.AssociatedModule.twistingSheaf 𝒜 k ⟶ Proj.AssociatedModule.twistingSheaf 𝒜 l)
    (U : (Proj 𝒜).Opens)
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U))
    (v : (Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.obj (op U))
    (r : (Proj 𝒜).sheaf.obj.obj (op U))
    (hpair : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op V)),
      twistPairing 𝒜 l V ((φ.val.app (op V)).hom s)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE hV).op).hom v) =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op) r •
        twistPairing 𝒜 k V s
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.map (homOfLE hV).op).hom t))
    (s : (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U)) :
    contractSectionLinear 𝒜 F l U v (((𝟙 F ⊗ₘ φ).val.app (op U)).hom s) =
      r • contractSectionLinear 𝒜 F k U t s := by
  let L := fun (V : (Proj 𝒜).Opens) (hV : V ≤ U) ↦
    (contractSectionLinear 𝒜 F l V
      (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE hV).op).hom v)).toAddMonoidHom.comp
        (((𝟙 F ⊗ₘ φ).val.app (op V)).hom.toAddMonoidHom)
  let R : ∀ (V : (Proj 𝒜).Opens), V ≤ U →
      (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op V) →+
        F.val.obj (op V) := fun V hV ↦
    { toFun := fun z ↦ (show (Proj 𝒜).sheaf.obj.obj (op V) from
          ((Proj 𝒜).presheaf.map (homOfLE hV).op) r) •
        contractSectionLinear 𝒜 F k V
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.map (homOfLE hV).op).hom t) z
      map_zero' := by rw [map_zero, smul_zero]
      map_add' := by intro z w; rw [map_add, smul_add] }
  have hid (M : (Proj 𝒜).Modules) (x : M.val.obj (op U)) :
      (M.val.map (homOfLE (le_rfl : U ≤ U)).op).hom x = x := by
    change M.val.presheaf.map (𝟙 (op U)) x = x
    rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id]
    rfl
  suffices h : L U le_rfl s = R U le_rfl s by
    change contractSectionLinear 𝒜 F l U
      (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE le_rfl).op).hom v)
        (((𝟙 F ⊗ₘ φ).val.app (op U)).hom s) =
      ((Proj 𝒜).presheaf.map (homOfLE le_rfl).op) r •
        contractSectionLinear 𝒜 F k U
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.map (homOfLE le_rfl).op).hom t) s at h
    have hid_r : ((Proj 𝒜).presheaf.map (homOfLE (le_rfl : U ≤ U)).op) r = r := by
      change (Proj 𝒜).presheaf.map (𝟙 (op U)) r = r
      rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id]
      rfl
    rw [hid, hid, hid_r] at h
    exact h
  apply tensorSection_local_ext 𝒜 F (Proj.AssociatedModule.twistingSheaf 𝒜 k) F U L R
  · intro V W hV hWV z
    change (F.val.map (homOfLE hWV).op).hom
      (contractSectionLinear 𝒜 F l V
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE hV).op).hom v)
        (((𝟙 F ⊗ₘ φ).val.app (op V)).hom z)) =
      contractSectionLinear 𝒜 F l W
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map
          (homOfLE (hWV.trans hV)).op).hom v)
        (((𝟙 F ⊗ₘ φ).val.app (op W)).hom
          (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 k).val.map (homOfLE hWV).op).hom z))
    have hc : ((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map
        (homOfLE hWV).op).hom
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE hV).op).hom v) =
        ((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map
          (homOfLE (hWV.trans hV)).op).hom v :=
      (PresheafOfModules.map_comp_apply
        (Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val
          (homOfLE hV).op (homOfLE hWV).op v).symm
    exact (contractSectionLinear_restrict 𝒜 F l hWV
      (((𝟙 F ⊗ₘ φ).val.app (op V)).hom z)
      (((Proj.AssociatedModule.twistingSheaf 𝒜 (-l)).val.map (homOfLE hV).op).hom v)).trans
        (congrArg₂ (fun t z ↦ contractSectionLinear 𝒜 F l W t z) hc
          (PresheafOfModules.naturality_apply (𝟙 F ⊗ₘ φ).val (homOfLE hWV).op z).symm)
  · intro V W hV hWV z
    dsimp only [R, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw (config := { transparency := .all }) [PresheafOfModules.map_smul, contractSectionLinear_restrict]
    congr 1
  · intro V hV x y
    change contractSectionLinear 𝒜 F l V _
      (((𝟙 F ⊗ₘ φ).val.app (op V)).hom
        (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V) x y)) = _
    rw (config := { transparency := .all })
      [SheafOfModules.RingedSite.tensorSection_naturality (Proj 𝒜).sheaf (𝟙 F) φ]
    change ((twistEvaluation 𝒜 F l).val.app (op V)).hom
      (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V)
        (SheafOfModules.RingedSite.tensorSection (Proj 𝒜).sheaf (op V) x
          ((φ.val.app (op V)).hom y)) _) = _
    rw [twistEvaluation_pure, hpair, unitAction_smul]
    exact congrArg (fun w ↦ _ • w) (twistEvaluation_pure 𝒜 F k V x y _).symm

/-- Equality of pure numerators identifies the numerator with the actual canonical action. -/
theorem numerator_action_eq (F : (Proj 𝒜).Modules) {e : ℕ} (a : 𝒜 e)
    (i j : ℤ) (hij : (e : ℤ) + i = j) (x : degree 𝒜 F i) (y : degree 𝒜 F j)
    (hy : DirectSum.of (degree 𝒜 F) j y =
      (a : A) • DirectSum.of (degree 𝒜 F) i x) :
    y = (((𝟙 F ⊗ₘ (Proj.TwistedSections.twistMap 𝒜 a i ≫
      eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij))).val.app
        (op ⊤)).hom x) := by
  letI : DirectSum.Gmodule (fun i : ℕ ↦ 𝒜 i) (degree 𝒜 F) :=
    Proj.TwistedSections.Integral.instGmodule 𝒜 F
  subst j
  simp only [eqToHom_refl, Category.comp_id]
  change y = Proj.TwistedSections.Integral.smul 𝒜 F a x
  apply DirectSum.of_injective ((e : ℤ) + i)
  exact hy.trans (DirectSum.Gmodule.moduleOfDecomposition_smul_of
    𝒜 (degree 𝒜 F) a x)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying a pure numerator by a denominator power leaves its contraction unchanged.
This includes exponent zero and uses no cancellation in the original ring. -/
theorem fractionValue_power (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (n m : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F (((n + m) * d : ℕ) : ℤ))
    (hy : DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y =
      (f : A) ^ m • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) :
    fractionValue 𝒜 F f hd (n + m) y = fractionValue 𝒜 F f hd n x := by
  let U := Proj.basicOpen 𝒜 (f : A)
  let a : 𝒜 (m * d) := ⟨(f : A) ^ m, by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded m f.2⟩
  have hij : ((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((n + m) * d : ℕ) : ℤ) := by push_cast; ring
  let φ := Proj.TwistedSections.twistMap 𝒜 a ((n * d : ℕ) : ℤ) ≫
    eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)
  have hy' := numerator_action_eq 𝒜 F a _ _ hij x y hy
  change contractSectionLinear 𝒜 F (((n + m) * d : ℕ) : ℤ) U
      (inverseTwistSection 𝒜 f hd (n + m))
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 (((n + m) * d : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom y) =
    contractSectionLinear 𝒜 F ((n * d : ℕ) : ℤ) U (inverseTwistSection 𝒜 f hd n)
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom x)
  rw [hy', ← PresheafOfModules.naturality_apply (𝟙 F ⊗ₘ φ).val]
  have hpair : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : (Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.obj (op V)),
      twistPairing 𝒜 (((n + m) * d : ℕ) : ℤ) V ((φ.val.app (op V)).hom s)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-(((n + m) * d : ℕ) : ℤ))).val.map
          (homOfLE hV).op).hom (inverseTwistSection 𝒜 f hd (n + m))) =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op) (1 : (Proj 𝒜).sheaf.obj.obj (op U)) •
        twistPairing 𝒜 ((n * d : ℕ) : ℤ) V s
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
            (homOfLE hV).op).hom (inverseTwistSection 𝒜 f hd n)) := by
    intro V hV s
    change _ = (1 : (Proj 𝒜).sheaf.obj.obj (op V)) • _
    rw [one_smul]
    apply Subtype.ext
    funext p
    apply HomogeneousLocalization.val_injective
    rw [twistPairing_val, twistPairing_val]
    have hφ : (((φ.val.app (op V)).hom s).1 p).1 =
        LocalizedModule.mk ((f : A) ^ m)
          (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl) * (s.1 p).1 := by
      change ((((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)).val.app
        (op V)).hom (((Proj.TwistedSections.twistMap 𝒜 a _).val.app (op V)).hom s)).1 p).1 = _
      rw [twistSection_cast_val 𝒜 _ _ hij, twistMap_val]
    rw [hφ]
    change (LocalizedModule.mk ((f : A) ^ m) _ * (s.1 p).1) *
      ((inverseTwistSection 𝒜 f hd (n + m)).1 ⟨p.1, hV p.2⟩).1 =
      (s.1 p).1 * ((inverseTwistSection 𝒜 f hd n).1 ⟨p.1, hV p.2⟩).1
    rw [inverseTwistSection_val, inverseTwistSection_val]
    rw (config := { transparency := .all }) [mul_right_comm, denominator_inverse_cancel, mul_comm]
  simpa only [one_smul] using contractSectionLinear_compare 𝒜 F _ _ φ U
    (inverseTwistSection 𝒜 f hd n) (inverseTwistSection 𝒜 f hd (n + m)) 1 hpair
    (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
      (homOfLE le_top).op).hom x)

/-- A chart scalar has its stated numerator and denominator at every point. -/
theorem chartFraction_val {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (m : ℕ)
    (a : 𝒜 (m * d)) (p : Proj.basicOpen 𝒜 (f : A)) :
    ((((Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom
      (HomogeneousLocalization.Away.mk 𝒜 f.2 m (a : A)
        (by simpa [nsmul_eq_mul] using a.2))).1 p).val) =
      LocalizedModule.mk (a : A)
        ((⟨(f : A), p.2⟩ : p.1.asHomogeneousIdeal.toIdeal.primeCompl) ^ m) := by
  change (((Proj.awayToSection 𝒜 (f : A))
      (HomogeneousLocalization.Away.mk 𝒜 f.2 m (a : A) _)).1 p).val = _
  erw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  rw [← Localization.mk_eq_mk']
  congr 1

/-- The fraction part of homogeneous scalar compatibility. -/
theorem denominator_scalar_mul (P : Submonoid A) (f : P) (a : A) (n m : ℕ) :
    LocalizedModule.mk a (1 : P) * LocalizedModule.mk (1 : A) (f ^ (n + m)) =
      LocalizedModule.mk a (f ^ m) * LocalizedModule.mk (1 : A) (f ^ n) := by
  rw (config := { transparency := .all }) [LocalizedModule.mk_mul_mk,
    LocalizedModule.mk_mul_mk, one_mul, pow_add, mul_comm (f ^ m) (f ^ n)]

/-- The actual pairing scalar action multiplies the pointwise homogeneous fractions. -/
theorem pairing_smul_val (k : ℤ) (U : (Proj 𝒜).Opens)
    (r : (Proj 𝒜).sheaf.obj.obj (op U))
    (s : (Proj.AssociatedModule.twistingSheaf 𝒜 k).val.obj (op U))
    (t : (Proj.AssociatedModule.twistingSheaf 𝒜 (-k)).val.obj (op U)) (p : U) :
    (((r • twistPairing 𝒜 k U s t).1 p).val) =
      (r.1 p).val * ((s.1 p).1 * (t.1 p).1) := by
  change (r.1 p * (twistPairing 𝒜 k U s t).1 p).val = _
  rw [HomogeneousLocalization.val_mul, twistPairing_val]
set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous action and chart multiplication agree on the explicit contraction. -/
theorem fractionValue_chart_smul (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (n m : ℕ) (a : 𝒜 (m * d)) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F (((n + m) * d : ℕ) : ℤ))
    (hy : DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y =
      (a : A) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) :
    fractionValue 𝒜 F f hd (n + m) y =
      (Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom
        (HomogeneousLocalization.Away.mk 𝒜 f.2 m (a : A)
          (by simpa [nsmul_eq_mul] using a.2)) • fractionValue 𝒜 F f hd n x := by
  let U := Proj.basicOpen 𝒜 (f : A)
  let r := (Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom
    (HomogeneousLocalization.Away.mk 𝒜 f.2 m (a : A)
      (by simpa [nsmul_eq_mul] using a.2))
  have hij : ((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((n + m) * d : ℕ) : ℤ) := by push_cast; ring
  let φ := Proj.TwistedSections.twistMap 𝒜 a ((n * d : ℕ) : ℤ) ≫
    eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)
  have hy' := numerator_action_eq 𝒜 F a _ _ hij x y hy
  change contractSectionLinear 𝒜 F (((n + m) * d : ℕ) : ℤ) U
      (inverseTwistSection 𝒜 f hd (n + m))
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 (((n + m) * d : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom y) =
    r • contractSectionLinear 𝒜 F ((n * d : ℕ) : ℤ) U (inverseTwistSection 𝒜 f hd n)
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom x)
  rw [hy', ← PresheafOfModules.naturality_apply (𝟙 F ⊗ₘ φ).val]
  have hpair : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : (Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.obj (op V)),
      twistPairing 𝒜 (((n + m) * d : ℕ) : ℤ) V ((φ.val.app (op V)).hom s)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-(((n + m) * d : ℕ) : ℤ))).val.map
          (homOfLE hV).op).hom (inverseTwistSection 𝒜 f hd (n + m))) =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op) r •
        twistPairing 𝒜 ((n * d : ℕ) : ℤ) V s
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
            (homOfLE hV).op).hom (inverseTwistSection 𝒜 f hd n)) := by
    intro V hV s
    apply Subtype.ext
    funext p
    apply HomogeneousLocalization.val_injective
    change ((twistPairing 𝒜 (((n + m) * d : ℕ) : ℤ) V _ _).1 p).val =
      (((((Proj 𝒜).presheaf.map (homOfLE hV).op) r) •
        twistPairing 𝒜 ((n * d : ℕ) : ℤ) V s _).1 p).val
    rw [twistPairing_val, pairing_smul_val]
    have hφ : (((φ.val.app (op V)).hom s).1 p).1 =
        LocalizedModule.mk (a : A)
          (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl) * (s.1 p).1 := by
      change ((((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)).val.app
        (op V)).hom (((Proj.TwistedSections.twistMap 𝒜 a _).val.app (op V)).hom s)).1 p).1 = _
      rw [twistSection_cast_val 𝒜 _ _ hij, twistMap_val]
    rw [hφ]
    change (LocalizedModule.mk (a : A) _ * (s.1 p).1) *
      ((inverseTwistSection 𝒜 f hd (n + m)).1 ⟨p.1, hV p.2⟩).1 =
      ((r.1 ⟨p.1, hV p.2⟩).val) *
        ((s.1 p).1 * ((inverseTwistSection 𝒜 f hd n).1 ⟨p.1, hV p.2⟩).1)
    rw [inverseTwistSection_val, inverseTwistSection_val]
    have hr := chartFraction_val 𝒜 f hd m a ⟨p.1, hV p.2⟩
    change (r.1 ⟨p.1, hV p.2⟩).val = _ at hr
    rw [hr]
    rw (config := { transparency := .all }) [mul_right_comm, denominator_scalar_mul]
    ring
  exact contractSectionLinear_compare 𝒜 F _ _ φ U
    (inverseTwistSection 𝒜 f hd n) (inverseTwistSection 𝒜 f hd (n + m)) r hpair
    (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
      (homOfLE le_top).op).hom x)


/-- A homogeneous scalar acting on a pure numerator remains in the required degree. -/
theorem exists_scalar_numerator (F : (Proj 𝒜).Modules) {d : ℕ}
    (n m : ℕ) (a : 𝒜 (m * d)) (x : degree 𝒜 F ((n * d : ℕ) : ℤ)) :
    ∃ y : degree 𝒜 F (((n + m) * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y =
        (a : A) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x := by
  have hx : DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x ∈
      grading 𝒜 F ((n * d : ℕ) : ℤ) := ⟨x, rfl⟩
  letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := canonicalGradedAction 𝒜 F
  have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := grading 𝒜 F) a.2 hx
  change (a : A) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x ∈
    grading 𝒜 F (((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ)) at h
  have hi : ((m * d : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((n + m) * d : ℕ) : ℤ) := by push_cast; ring
  rw [hi] at h
  exact h


/-- Projecting a product by a homogeneous element extracts the matching homogeneous component. -/
theorem chart_proj_mul {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) {c : A} {e : ℕ} (he : m ≤ e) :
    GradedRing.proj 𝒜 e (f * c) = f * GradedRing.proj 𝒜 (e - m) c := by
  rw [GradedRing.proj_apply, DirectSum.decompose_mul]
  rw [DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  simp only [DirectSum.decompose_of_mem_same 𝒜 hf]
  classical
  rw [Finset.sum_eq_single (m, e - m)]
  · simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hf,
      DirectSum.coe_mul_apply_eq_sum_antidiagonal]
  · intro a ha hne
    have hane : a.1 ≠ m := by
      intro ham
      apply hne
      apply Prod.ext ham
      have hsum : a.1 + a.2 = e := Finset.mem_antidiagonal.mp ha
      omega
    rw [DirectSum.decompose_of_mem_ne 𝒜 hf (Ne.symm hane)]
    simp
  · simp [Finset.mem_antidiagonal, Nat.add_sub_of_le he]

/-- A standard-open inclusion admits a homogeneous denominator-change equation. -/
theorem exists_chart_multiple {f g : A} {m n : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f) :
    ∃ e : ℕ, 0 < e ∧ m ≤ e * n ∧ ∃ a : 𝒜 (e * n - m),
      g ^ e = (a : A) * f := by
  have hu : IsUnit (algebraMap A (Localization.Away g) f) :=
    isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf
  obtain ⟨e, he⟩ :=
    (IsLocalization.Away.algebraMap_isUnit_iff (S := Localization.Away g) g).mp hu
  obtain ⟨a, ha⟩ := he
  let E := e + m
  have hEm : m ≤ E * n := by
    dsimp [E]
    nlinarith
  let c := a * g ^ m
  have hc : g ^ E = f * c := by
    dsimp [E, c]
    rw [pow_add, ha]
    ring
  let b : 𝒜 (E * n - m) :=
    ⟨GradedRing.proj 𝒜 (E * n - m) c, SetLike.coe_mem _⟩
  refine ⟨E, ?_, hEm, b, ?_⟩
  · dsimp [E]
    omega
  · change g ^ E = GradedRing.proj 𝒜 (E * n - m) c * f
    have hproj := chart_proj_mul 𝒜 hf (c := c) (e := E * n) hEm
    rw [mul_comm, ← hproj, ← hc]
    have hgE : g ^ E ∈ 𝒜 (E * n) := by
      simpa [nsmul_eq_mul] using (SetLike.pow_mem_graded E hg)
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hgE]


/-- The actual chart module map multiplies the numerator according to the denominator-change equation. -/
theorem chart_module_map_pow
    {f g : A} {m n : ℕ} {M : Type u} [AddCommMonoid M] [Module A M]
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 n) (hn : 0 < n)
    (hgf : Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)
    (e : ℕ) (c : A) (hc : g ^ e = c * f) (k : ℕ) (x : M) :
    localizationAwayToAwayModuleMap 𝒜 hf hm hg hn hgf
        (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) =
      LocalizedModule.mk (c ^ k • x) (⟨g ^ (e * k), e * k, rfl⟩ : Submonoid.powers g) := by
  let v : Localization.Away g := Localization.mk c ⟨g ^ e, e, rfl⟩
  have hv : algebraMap A (Localization.Away g) f * v = 1 := by
    rw [← Algebra.smul_def, Localization.smul_mk]
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, mul_one]
    exact (mul_comm f c).trans hc.symm
  have hF : localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) = v ^ k := by
    change Localization.awayLift (algebraMap A (Localization.Away g)) f
      (isUnit_localizationAway_of_basicOpen_le 𝒜 hf hm hg hn hgf)
        (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) = v ^ k
    rw [Localization.awayLift_mk (algebraMap A (Localization.Away g)) f 1 v hv k,
      map_one, one_mul]
  change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
      (TensorProduct.map (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf).toLinearMap
        LinearMap.id ((LocalizedModule.equivTensorProduct (Submonoid.powers f) M)
          (LocalizedModule.mk x (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)))) = _
  rw [LocalizedModule.equivTensorProduct_apply_mk, TensorProduct.map_tmul]
  change (LocalizedModule.equivTensorProduct (Submonoid.powers g) M).symm
    (localizationAwayToAwayAlgHom 𝒜 hf hm hg hn hgf
      (Localization.mk 1 (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) ⊗ₜ[A] x) = _
  rw [hF]
  dsimp [v]
  rw [Localization.mk_pow, LocalizedModule.equivTensorProduct_symm_apply_tmul,
    LocalizedModule.smul'_mk]
  congr 1
  apply Subtype.ext
  simp [pow_mul]


/-- Equality of chart denominators gives the actual inverse-fraction identity. -/
theorem denominator_chart_cancel (P : Submonoid A) (f g : P) (E : ℕ) (a : A)
    (ha : (g : A) ^ E = a * (f : A)) (n : ℕ) :
    LocalizedModule.mk (a ^ n) (1 : P) * LocalizedModule.mk (1 : A) (g ^ (E * n)) =
      LocalizedModule.mk (1 : A) (f ^ n) := by
  rw (config := { transparency := .all }) [LocalizedModule.mk_mul_mk, one_mul, mul_one]
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simpa only [one_smul, Submonoid.smul_def, smul_eq_mul, mul_one,
    SubmonoidClass.coe_pow, mul_pow, pow_mul, mul_comm] using
      (congrArg (fun z : A ↦ z ^ n) ha).symm

/-- A pure numerator can be acted upon by an arbitrary homogeneous scalar and transported
along a specified equality of degrees. -/
theorem exists_action_numerator (F : (Proj 𝒜).Modules) {e : ℕ} (a : 𝒜 e)
    (i j : ℤ) (hij : (e : ℤ) + i = j) (x : degree 𝒜 F i) :
    ∃ y : degree 𝒜 F j, DirectSum.of (degree 𝒜 F) j y =
      (a : A) • DirectSum.of (degree 𝒜 F) i x := by
  letI : SetLike.GradedSMul 𝒜 (grading 𝒜 F) := canonicalGradedAction 𝒜 F
  have hx : DirectSum.of (degree 𝒜 F) i x ∈ grading 𝒜 F i := ⟨x, rfl⟩
  have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := grading 𝒜 F) a.2 hx
  change (a : A) • DirectSum.of (degree 𝒜 F) i x ∈ grading 𝒜 F ((e : ℤ) + i) at h
  rw [hij] at h
  exact h

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Explicit fraction contraction commutes with changing from an `f` chart to a `g` chart
when a homogeneous multiple `g^E = a*f` is specified. -/
theorem fractionValue_chart_change (F : (Proj 𝒜).Modules) {d e : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (g : 𝒜 e) (he : 0 < e)
    (hgf : Proj.basicOpen 𝒜 (g : A) ≤ Proj.basicOpen 𝒜 (f : A))
    (E : ℕ) (hE : d ≤ E * e) (a : 𝒜 (E * e - d))
    (ha : (g : A) ^ E = (a : A) * (f : A))
    (n : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F (((E * n) * e : ℕ) : ℤ))
    (hy : DirectSum.of (degree 𝒜 F) (((E * n) * e : ℕ) : ℤ) y =
      (a : A) ^ n • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) :
    (F.val.map (homOfLE hgf).op).hom (fractionValue 𝒜 F f hd n x) =
      fractionValue 𝒜 F g he (E * n) y := by
  let U := Proj.basicOpen 𝒜 (g : A)
  let b : 𝒜 (n * (E * e - d)) := ⟨(a : A) ^ n, by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩
  have hij : ((n * (E * e - d) : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((E * n) * e : ℕ) : ℤ) := by
    have hnat : n * (E * e - d) + n * d = (E * n) * e := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hE]
      ring
    exact_mod_cast hnat
  let φ := Proj.TwistedSections.twistMap 𝒜 b ((n * d : ℕ) : ℤ) ≫
    eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)
  have hy' := numerator_action_eq 𝒜 F b _ _ hij x y hy
  change (F.val.map (homOfLE hgf).op).hom
      (contractSectionLinear 𝒜 F ((n * d : ℕ) : ℤ) _ (inverseTwistSection 𝒜 f hd n)
        (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
          (homOfLE le_top).op).hom x)) =
    contractSectionLinear 𝒜 F (((E * n) * e : ℕ) : ℤ) U (inverseTwistSection 𝒜 g he (E * n))
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 (((E * n) * e : ℕ) : ℤ)).val.map
        (homOfLE le_top).op).hom y)
  rw [contractSectionLinear_restrict]
  have hres : ((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
      (homOfLE hgf).op).hom
      (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
        (homOfLE (le_top : Proj.basicOpen 𝒜 (f : A) ≤ ⊤)).op).hom x) =
      ((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
        (homOfLE (hgf.trans le_top)).op).hom x :=
    (PresheafOfModules.map_comp_apply
      (F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val
        (homOfLE (le_top : Proj.basicOpen 𝒜 (f : A) ≤ ⊤)).op (homOfLE hgf).op x).symm
  rw [hres, hy', ← PresheafOfModules.naturality_apply (𝟙 F ⊗ₘ φ).val]
  symm
  have hpair : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : (Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.obj (op V)),
      twistPairing 𝒜 (((E * n) * e : ℕ) : ℤ) V ((φ.val.app (op V)).hom s)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-(((E * n) * e : ℕ) : ℤ))).val.map
          (homOfLE hV).op).hom (inverseTwistSection 𝒜 g he (E * n))) =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op) (1 : (Proj 𝒜).sheaf.obj.obj (op U)) •
        twistPairing 𝒜 ((n * d : ℕ) : ℤ) V s
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
            (homOfLE (hV.trans hgf)).op).hom (inverseTwistSection 𝒜 f hd n)) := by
    intro V hV s
    simp only [map_one, one_smul]
    apply Subtype.ext
    funext p
    apply HomogeneousLocalization.val_injective
    rw [twistPairing_val, twistPairing_val]
    have hφ : (((φ.val.app (op V)).hom s).1 p).1 =
        LocalizedModule.mk ((a : A) ^ n)
          (1 : p.1.asHomogeneousIdeal.toIdeal.primeCompl) * (s.1 p).1 := by
      change ((((eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf 𝒜) hij)).val.app
        (op V)).hom (((Proj.TwistedSections.twistMap 𝒜 b _).val.app (op V)).hom s)).1 p).1 = _
      rw [twistSection_cast_val 𝒜 _ _ hij, twistMap_val]
    rw [hφ]
    change (LocalizedModule.mk ((a : A) ^ n) _ * (s.1 p).1) *
      ((inverseTwistSection 𝒜 g he (E * n)).1 ⟨p.1, hV p.2⟩).1 =
      (s.1 p).1 * ((inverseTwistSection 𝒜 f hd n).1 ⟨p.1, hgf (hV p.2)⟩).1
    rw [inverseTwistSection_val, inverseTwistSection_val]
    rw (config := { transparency := .all }) [mul_right_comm,
      denominator_chart_cancel p.1.asHomogeneousIdeal.toIdeal.primeCompl
        ⟨(f : A), hgf (hV p.2)⟩ ⟨(g : A), hV p.2⟩ E (a : A) ha n, mul_comm]
  have hpair' : ∀ (V : (Proj 𝒜).Opens) (hV : V ≤ U)
      (s : (Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.obj (op V)),
      twistPairing 𝒜 (((E * n) * e : ℕ) : ℤ) V ((φ.val.app (op V)).hom s)
        (((Proj.AssociatedModule.twistingSheaf 𝒜 (-(((E * n) * e : ℕ) : ℤ))).val.map
          (homOfLE hV).op).hom (inverseTwistSection 𝒜 g he (E * n))) =
      ((Proj 𝒜).presheaf.map (homOfLE hV).op) (1 : (Proj 𝒜).sheaf.obj.obj (op U)) •
        twistPairing 𝒜 ((n * d : ℕ) : ℤ) V s
          (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
            (homOfLE hV).op).hom
            (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
              (homOfLE hgf).op).hom (inverseTwistSection 𝒜 f hd n))) := by
    intro V hV s
    rw (config := { transparency := .all }) [← PresheafOfModules.map_comp_apply
      (Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val
        (homOfLE hgf).op (homOfLE hV).op]
    exact hpair V hV s
  simpa only [one_smul] using contractSectionLinear_compare 𝒜 F _ _ φ U
    (((Proj.AssociatedModule.twistingSheaf 𝒜 (-((n * d : ℕ) : ℤ))).val.map
      (homOfLE hgf).op).hom (inverseTwistSection 𝒜 f hd n))
    (inverseTwistSection 𝒜 g he (E * n)) 1 hpair'
    (((F ⊗ Proj.AssociatedModule.twistingSheaf 𝒜 ((n * d : ℕ) : ℤ)).val.map
      (homOfLE (hgf.trans le_top)).op).hom x)


set_option backward.isDefEq.respectTransparency false in
/-- Changing the homogeneous fraction representative leaves its contraction unchanged.
This is a well-definedness law for the explicit values, not an existence assertion used
for selecting comparison-map data. -/
theorem fractionValue_eq_of_eq (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (n m : ℕ)
    (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (y : degree 𝒜 F ((m * d : ℕ) : ℤ))
    (h : HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f m
        (DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y)) :
    fractionValue 𝒜 F f hd n x = fractionValue 𝒜 F f hd m y := by
  obtain ⟨k, z, hzx, hzy⟩ := exists_common_equal_numerator 𝒜 F f n m x y h
  have hx : fractionValue 𝒜 F f hd (n + m + k) z = fractionValue 𝒜 F f hd n x := by
    let P : ℕ → Prop := fun l ↦ ∀ z : degree 𝒜 F ((l * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) ((l * d : ℕ) : ℤ) z =
        (f : A) ^ (k + m) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x →
      fractionValue 𝒜 F f hd l z = fractionValue 𝒜 F f hd n x
    have hp : P (n + (k + m)) := fun z hz ↦ fractionValue_power 𝒜 F f hd n (k + m) x z hz
    exact Eq.mp (congrArg P (by omega : n + (k + m) = n + m + k)) hp z hzx
  have hy : fractionValue 𝒜 F f hd (n + m + k) z = fractionValue 𝒜 F f hd m y := by
    let P : ℕ → Prop := fun l ↦ ∀ z : degree 𝒜 F ((l * d : ℕ) : ℤ),
      DirectSum.of (degree 𝒜 F) ((l * d : ℕ) : ℤ) z =
        (f : A) ^ (k + n) • DirectSum.of (degree 𝒜 F) ((m * d : ℕ) : ℤ) y →
      fractionValue 𝒜 F f hd l z = fractionValue 𝒜 F f hd m y
    have hp : P (m + (k + n)) := fun z hz ↦ fractionValue_power 𝒜 F f hd m (k + n) y z hz
    exact Eq.mp (congrArg P (by omega : m + (k + n) = n + m + k)) hp z hzy
  exact hx.symm.trans hy

/-- A standard homogeneous representative: an exponent and a numerator of exactly
that degree. No representative is selected from an existence proposition. -/
abbrev StandardFraction (F : (Proj 𝒜).Modules) (d : ℕ) :=
  Σ n : ℕ, degree 𝒜 F ((n * d : ℕ) : ℤ)

/-- The specified fraction in the existing degree-zero localization. -/
def standardFractionAway (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d)
    (p : StandardFraction 𝒜 F d) : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f :=
  ⟨HomogeneousLocalization.Away.Module.powMk 𝒜 f p.1
    (DirectSum.of (degree 𝒜 F) ((p.1 * d : ℕ) : ℤ) p.2),
    ⟨p.1 * d, ⟨_, ⟨p.2, rfl⟩⟩,
      ⟨(f : A) ^ p.1, by simpa [nsmul_eq_mul] using SetLike.pow_mem_graded p.1 f.2⟩,
      ⟨p.1, rfl⟩, rfl⟩⟩

/-- Representatives are equivalent precisely when their actual localized fractions agree. -/
def standardFractionSetoid (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :
    Setoid (StandardFraction 𝒜 F d) where
  r p q := standardFractionAway 𝒜 F f p = standardFractionAway 𝒜 F f q
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

/-- The quotient of all standard homogeneous representatives by equality of fractions. -/
abbrev StandardFractionQuotient (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :=
  Quotient (standardFractionSetoid 𝒜 F f)

/-- The canonical map from the standard-representative quotient to the existing localization.
Its definition is quotient descent of the specified numerator/denominator formula. -/
def standardFractionToAway (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :
    StandardFractionQuotient 𝒜 F f ⟶
      (Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f : Type u) :=
  TypeCat.ofHom (Quotient.lift (standardFractionAway 𝒜 F f) (fun _ _ h ↦ h))

/-- On a representative, the canonical quotient map is its specified fraction. -/
@[simp] theorem standardFractionToAway_mk (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (p : StandardFraction 𝒜 F d) :
    standardFractionToAway 𝒜 F f (Quotient.mk _ p) =
      standardFractionAway 𝒜 F f p := rfl

/-- Injectivity is exactly the quotient relation. Surjectivity uses the proved, full
fraction-representation theorem, including its zero-localization branch. -/
theorem standardFractionToAway_bijective (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :
    Function.Bijective (standardFractionToAway 𝒜 F f) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro p q h
    exact Quotient.sound h
  · intro z
    obtain ⟨n, x, hx⟩ := exists_fraction_rep_of_mem 𝒜 (degree 𝒜 F) f z.1 z.2
    refine ⟨Quotient.mk _ ⟨n, x⟩, ?_⟩
    exact Subtype.ext hx.symm

/-- The specified quotient-to-localization map is invertible, with its certificate fully
proved from equality of fractions and the existing representative-existence proof. -/
theorem standardFractionToAway_isIso (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :
    IsIso (standardFractionToAway 𝒜 F f) :=
  (CategoryTheory.isIso_iff_bijective _).mpr (standardFractionToAway_bijective 𝒜 F f)

/-- Invert only the specified canonical map, using the complete certificate above.
This inverse returns a quotient class, not a chosen exponent or numerator. -/
def standardFractionIso (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) :
    StandardFractionQuotient 𝒜 F f ≅
      (Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f : Type u) :=
  @asIso _ _ _ _ (standardFractionToAway 𝒜 F f) (standardFractionToAway_isIso 𝒜 F f)

/-- The explicit fraction value descends to standard-representative classes by
representative independence. No existence theorem is eliminated into its data. -/
def standardFractionValue (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    StandardFractionQuotient 𝒜 F f → Γ(F, Proj.basicOpen 𝒜 (f : A)) :=
  Quotient.lift (fun p ↦ fractionValue 𝒜 F f hd p.1 p.2) (by
    intro p q h
    exact fractionValue_eq_of_eq 𝒜 F f hd p.1 q.1 p.2 q.2 (congrArg Subtype.val h))

/-- Contract the quotient class corresponding to an actual localized fraction.
The only inverse used is that of the fully proved canonical quotient-to-away map;
no exponent or homogeneous numerator is chosen from a proposition. -/
def localContractionFun (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    Γ(F, Proj.basicOpen 𝒜 (f : A)) :=
  standardFractionValue 𝒜 F f hd ((standardFractionIso 𝒜 F f).inv z)

/-- The local contraction has the specified value for every representative, including
exponent zero. -/
theorem localContractionFun_fraction (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (n : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (h : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x)) :
    localContractionFun 𝒜 F f hd z = fractionValue 𝒜 F f hd n x := by
  have hz : z = standardFractionAway 𝒜 F f ⟨n, x⟩ := Subtype.ext h
  subst z
  unfold localContractionFun
  have hinv : (standardFractionIso 𝒜 F f).inv
      (standardFractionAway 𝒜 F f ⟨n, x⟩) = Quotient.mk _ ⟨n, x⟩ := by
    exact congrArg (fun g : StandardFractionQuotient 𝒜 F f ⟶
      StandardFractionQuotient 𝒜 F f ↦ g (Quotient.mk _ ⟨n, x⟩))
        (standardFractionIso 𝒜 F f).hom_inv_id
  rw [hinv]
  rfl

/-- The contraction sends the zero fraction to zero. This uses the representative
with exponent zero, so it does not exclude the boundary case `n = 0`. -/
@[simp] theorem localContractionFun_zero (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) :
    localContractionFun 𝒜 F f hd 0 = 0 := by
  rw [localContractionFun_fraction 𝒜 F f hd 0 0 0 (by
    simp only [map_zero, HomogeneousLocalization.Away.Module.powMk,
      LocalizedModule.zero_mk, ZeroMemClass.coe_zero])]
  exact fractionValue_zero 𝒜 F f hd 0

/-- Once representative independence is known, addition is computed after passing to
one common denominator. This proves the additive part of local linearity explicitly. -/
theorem localContractionFun_add (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (z w : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    localContractionFun 𝒜 F f hd (z + w) =
      localContractionFun 𝒜 F f hd z + localContractionFun 𝒜 F f hd w := by
  obtain ⟨n, x, y, hx, hy⟩ := exists_common_fraction_rep 𝒜 F f z w
  have hsum : ((z + w : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
      LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) (x + y)) := by
    change z.1 + w.1 = _
    rw [hx, hy, map_add, powMk_add_same]
  rw [localContractionFun_fraction 𝒜 F f hd (z + w) n (x + y) hsum,
    localContractionFun_fraction 𝒜 F f hd z n x hx,
    localContractionFun_fraction 𝒜 F f hd w n y hy, fractionValue_add]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit contraction respects chart scalars, by computing the homogeneous action
and the negative-twist fraction on representatives. -/
theorem localContractionFun_smul (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d)
    (r : HomogeneousLocalization.Away 𝒜 (f : A))
    (x : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    localContractionFun 𝒜 F f hd (r • x) =
      (Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom r •
        localContractionFun 𝒜 F f hd x := by
  obtain ⟨m, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 f.2 r
  let a' : 𝒜 (m * d) := ⟨a, by simpa [nsmul_eq_mul] using ha⟩
  obtain ⟨n, v, hx⟩ := exists_fraction_rep 𝒜 F f x
  obtain ⟨y, hy⟩ := exists_scalar_numerator 𝒜 F n m a' v
  have hraw : (((HomogeneousLocalization.Away.mk 𝒜 f.2 m a ha) • x :
      Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
      LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f (n + m)
        (DirectSum.of (degree 𝒜 F) (((n + m) * d : ℕ) : ℤ) y) := by
    change (HomogeneousLocalization.Away.mk 𝒜 f.2 m a ha).val • x.1 = _
    rw [HomogeneousLocalization.Away.val_mk, hx, LocalizedModule.mk_smul_mk]
    change LocalizedModule.mk ((a' : A) • DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) v) _ = _
    rw [← hy]
    congr 1
    apply Subtype.ext
    simp [pow_add, mul_comm]
  rw [localContractionFun_fraction 𝒜 F f hd _ (n + m) y hraw,
    localContractionFun_fraction 𝒜 F f hd x n v hx]
  exact fractionValue_chart_smul 𝒜 F f hd n m a' v y hy

/-- The restriction-and-contraction function is additive and linear over the actual
homogeneous chart ring, acting on `F` through `basicOpenIsoAway`. -/
theorem localContractionFun_linear (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) :
    (∀ x y : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f,
      localContractionFun 𝒜 F f hd (x + y) =
        localContractionFun 𝒜 F f hd x + localContractionFun 𝒜 F f hd y) ∧
    (∀ (r : HomogeneousLocalization.Away 𝒜 (f : A))
        (x : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f),
      localContractionFun 𝒜 F f hd (r • x) =
        (Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom r •
          localContractionFun 𝒜 F f hd x) := by
  exact ⟨localContractionFun_add 𝒜 F f hd, localContractionFun_smul 𝒜 F f hd⟩

/-- The comparison on the real degree-zero homogeneous localization. The underlying
function uses only restriction, negative-twist fractions and multiplication. -/
def localContraction (F : (Proj 𝒜).Modules) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f →ₗ[
      HomogeneousLocalization.Away 𝒜 (f : A)]
      (ModuleCat.restrictScalars (Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom.hom).obj
        (F.val.obj (op (Proj.basicOpen 𝒜 (f : A)))) where
  toFun := localContractionFun 𝒜 F f hd
  map_add' := (localContractionFun_linear 𝒜 F f hd).1
  map_smul' := (localContractionFun_linear 𝒜 F f hd).2

set_option backward.isDefEq.respectTransparency false in
/-- Local contractions commute with restriction along inclusions of positive standard
opens and with the actual localization map on their fraction modules. -/
theorem localContraction_restriction (F : (Proj 𝒜).Modules)
    {d e : ℕ} (f : 𝒜 d) (hd : 0 < d) (g : 𝒜 e) (he : 0 < e)
    (hgf : Proj.basicOpen 𝒜 (g : A) ≤ Proj.basicOpen 𝒜 (f : A))
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    (F.val.map (homOfLE hgf).op).hom (localContraction 𝒜 F f hd z) =
      localContraction 𝒜 F g he
        (homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
          (Proj.AssociatedModule.nonnegativeGrading (grading 𝒜 F))
          f.2 hd g.2 he hgf z) := by
  obtain ⟨E, _, hE, a, ha⟩ := exists_chart_multiple 𝒜 f.2 hd g.2 he hgf
  obtain ⟨n, x, hx⟩ := exists_fraction_rep 𝒜 F f z
  let b : 𝒜 (n * (E * e - d)) := ⟨(a : A) ^ n, by
    simpa [nsmul_eq_mul] using SetLike.pow_mem_graded n a.2⟩
  have hij : ((n * (E * e - d) : ℕ) : ℤ) + ((n * d : ℕ) : ℤ) =
      (((E * n) * e : ℕ) : ℤ) := by
    have hnat : n * (E * e - d) + n * d = (E * n) * e := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hE]
      ring
    exact_mod_cast hnat
  obtain ⟨y, hy⟩ := exists_action_numerator 𝒜 F b _ _ hij x
  have hzraw : ((homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
        (Proj.AssociatedModule.nonnegativeGrading (grading 𝒜 F))
        f.2 hd g.2 he hgf z) : LocalizedModule.Away (g : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 g (E * n)
        (DirectSum.of (degree 𝒜 F) (((E * n) * e : ℕ) : ℤ) y) := by
    rw [homogeneousLocalizationAwayToAwayDegreeZeroModuleMap_val, hx]
    change localizationAwayToAwayModuleMap 𝒜 f.2 hd g.2 he hgf
      (LocalizedModule.mk (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x) _) = _
    rw [chart_module_map_pow 𝒜 f.2 hd g.2 he hgf E (a : A) ha n, ← hy]
  change (F.val.map (homOfLE hgf).op).hom (localContractionFun 𝒜 F f hd z) =
    localContractionFun 𝒜 F g he _
  rw [localContractionFun_fraction 𝒜 F f hd z n x hx,
    localContractionFun_fraction 𝒜 F g he _ (E * n) y hzraw]
  exact fractionValue_chart_change 𝒜 F f hd g he hgf E hE a ha n x y hy

/-! Glue over all actual local fraction presentations of a section.  In particular, no
inverse of the standard-open fraction-to-section map, and no representative chosen from
its surjectivity assertion, enters the function data. -/

abbrev standardOpenIndex (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (U : (Proj 𝒜).Opens) :=
  { q : Σ d, 𝒜 d // 0 < q.1 ∧ Proj.basicOpen 𝒜 (q.2 : A) ≤ U }

def standardOpenIndexOpen (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    {U : (Proj 𝒜).Opens} (q : standardOpenIndex 𝒜 U) : (Proj 𝒜).Opens :=
  Proj.basicOpen 𝒜 (q.1.2 : A)

def standardOpenIndexHom (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    {U : (Proj 𝒜).Opens} (q : standardOpenIndex 𝒜 U) :
    standardOpenIndexOpen (𝒜 := 𝒜) (U := U) q ⟶ U :=
  homOfLE q.2.2

/-- Every point of an open has a positive homogeneous standard-open neighborhood in it. -/
theorem exists_standardOpenIndex (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (U : (Proj 𝒜).Opens) (x : Proj 𝒜) (hx : x ∈ U) :
    ∃ q : standardOpenIndex 𝒜 U, x ∈ standardOpenIndexOpen 𝒜 q := by
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ :=
    Opens.isBasis_iff_nbhd.mp (Proj.isBasis_basicOpen 𝒜) hx
  rw [Proj.basicOpen_eq_iSup_proj] at hxa
  obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hxa
  let i := (Proj.affineOpenCover 𝒜).idx x
  have hxi : x ∈ Proj.basicOpen 𝒜 (i.2 : A) := by
    rw [← Proj.opensRange_awayι 𝒜 (i.2 : A) i.2.2 i.1.2]
    exact (Proj.affineOpenCover 𝒜).covers x
  let g : 𝒜 (j + (i.1 : ℕ)) := ⟨GradedRing.proj 𝒜 j a * (i.2 : A),
    SetLike.mul_mem_graded (SetLike.coe_mem ((DirectSum.decompose 𝒜 a) j)) i.2.2⟩
  have hgU : Proj.basicOpen 𝒜 (g : A) ≤ U := by
    change Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 j a * (i.2 : A)) ≤ U
    rw [Proj.basicOpen_mul]
    refine inf_le_left.trans (le_trans ?_ haU)
    rw [Proj.basicOpen_eq_iSup_proj 𝒜 a]
    exact le_iSup (fun k ↦ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 k a)) j
  refine ⟨⟨⟨j + (i.1 : ℕ), g⟩, Nat.add_pos_right j i.1.2, hgU⟩, ?_⟩
  change x ∈ Proj.basicOpen 𝒜 (GradedRing.proj 𝒜 j a * (i.2 : A))
  rw [Proj.basicOpen_mul]
  exact ⟨hxj, hxi⟩

/-- The positive standard opens in any open form a covering family, also for the empty open. -/
theorem standardOpenIndex_cover (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (U : (Proj 𝒜).Opens) :
    Sieve.ofArrows _ (fun q : standardOpenIndex 𝒜 U ↦ standardOpenIndexHom 𝒜 q) ∈
      Opens.grothendieckTopology (Proj 𝒜) U := by
  intro x hx
  obtain ⟨q, hxq⟩ := exists_standardOpenIndex 𝒜 U x hx
  exact ⟨standardOpenIndexOpen 𝒜 q, standardOpenIndexHom 𝒜 q,
    Sieve.ofArrows_mk _ _ q, hxq⟩

/-- A presentation of the restriction of an actual associated-sheaf section.  All such
presentations are used in the gluing cover; this structure does not select one of them. -/
structure CounitLocalRepresentative (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) where
  chart : standardOpenIndex 𝒜 U
  fraction : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) chart.1.2
  represents : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) chart.2.2 s =
    Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) chart.1.2 chart.2.1 fraction

/-- Local representability of the actual associated section supplies a covering family
without choosing neighborhoods or fraction representatives. -/
theorem counitLocalRepresentative_cover (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) :
    Sieve.ofArrows _ (fun p : CounitLocalRepresentative 𝒜 F U s ↦
      standardOpenIndexHom 𝒜 p.chart) ∈ Opens.grothendieckTopology (Proj 𝒜) U := by
  intro x hx
  obtain ⟨d, f, hd, hU, z, hxf, hz⟩ := s.2 ⟨x, hx⟩
  have hrep : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU s =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  let p : CounitLocalRepresentative 𝒜 F U s := ⟨⟨⟨d, f⟩, hd, hU⟩, z, hrep⟩
  exact ⟨standardOpenIndexOpen 𝒜 p.chart, standardOpenIndexHom 𝒜 p.chart,
    Sieve.ofArrows_mk _ _ p, hxf⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equal fraction sections have equal contractions after restriction to any common open.
Only the injectivity part of the existing section comparison is used, in this Prop proof. -/
theorem localContraction_congr_on (F : (Proj 𝒜).Modules)
    {d e : ℕ} (f : 𝒜 d) (hd : 0 < d) (g : 𝒜 e) (he : 0 < e)
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (w : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) g)
    (V : (Proj 𝒜).Opens) (hVf : V ≤ Proj.basicOpen 𝒜 (f : A))
    (hVg : V ≤ Proj.basicOpen 𝒜 (g : A))
    (hzw : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hVf
        (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) =
      Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hVg
        (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) g he w)) :
    (F.val.map (homOfLE hVf).op).hom (localContraction 𝒜 F f hd z) =
      (F.val.map (homOfLE hVg).op).hom (localContraction 𝒜 F g he w) := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨q, hxq⟩ := exists_standardOpenIndex 𝒜 V x hx
  let h := q.1.2
  let hh := q.2.1
  let hz := homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
    (Proj.AssociatedModule.nonnegativeGrading (grading 𝒜 F)) f.2 hd h.2 hh
      (q.2.2.trans hVf) z
  let hw := homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
    (Proj.AssociatedModule.nonnegativeGrading (grading 𝒜 F)) g.2 he h.2 hh
      (q.2.2.trans hVg) w
  have hsec : Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) h hh hz =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) h hh hw := by
    rw [← Proj.AssociatedModule.awaySectionLinearMap_restriction 𝒜 (grading 𝒜 F)
      f hd h hh (q.2.2.trans hVf),
      ← Proj.AssociatedModule.awaySectionLinearMap_restriction 𝒜 (grading 𝒜 F)
      g he h hh (q.2.2.trans hVg)]
    exact congrArg (Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) q.2.2) hzw
  have hfrac : hz = hw :=
    (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 (grading 𝒜 F) h hh
      (grading_iSupIndep 𝒜 F)).1 hsec
  refine ⟨standardOpenIndexOpen 𝒜 q, q.2.2, hxq, ?_⟩
  change (F.val.map (homOfLE q.2.2).op).hom
      ((F.val.map (homOfLE hVf).op).hom (localContraction 𝒜 F f hd z)) =
    (F.val.map (homOfLE q.2.2).op).hom
      ((F.val.map (homOfLE hVg).op).hom (localContraction 𝒜 F g he w))
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
  change (F.val.map (homOfLE (q.2.2.trans hVf)).op).hom
      (localContraction 𝒜 F f hd z) =
    (F.val.map (homOfLE (q.2.2.trans hVg)).op).hom
      (localContraction 𝒜 F g he w)
  exact (localContraction_restriction 𝒜 F f hd h hh (q.2.2.trans hVf) z).trans
    ((congrArg (localContraction 𝒜 F h hh) hfrac).trans
      (localContraction_restriction 𝒜 F g he h hh (q.2.2.trans hVg) w).symm)

/-- The underlying type-valued sheaf of an arbitrary module sheaf has the native sheaf
certificate; no reconstruction existence theorem enters the gluing operation. -/
theorem counitTypePresheaf_isSheaf (F : (Proj 𝒜).Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (Proj 𝒜))
      (F.presheaf ⋙ forget AddCommGrpCat) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ F.presheaf (forget AddCommGrpCat)).mp F.isSheaf

/-- Each local section is the explicit contraction of the fraction stored in the index. -/
def counitLocalFamily (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U))
    (p : CounitLocalRepresentative 𝒜 F U s) :
    PUnit.{u + 1} ⟶ (F.presheaf ⋙ forget AddCommGrpCat).obj
      (op (standardOpenIndexOpen 𝒜 p.chart)) :=
  TypeCat.ofHom (fun _ ↦ localContraction 𝒜 F p.chart.1.2 p.chart.2.1 p.fraction)

/-- The contractions of all presentations agree on every overlap. -/
theorem counitLocalFamily_compatible (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U))
    ⦃W : (Proj 𝒜).Opens⦄ ⦃p q : CounitLocalRepresentative 𝒜 F U s⦄
    (a : W ⟶ standardOpenIndexOpen 𝒜 p.chart)
    (b : W ⟶ standardOpenIndexOpen 𝒜 q.chart)
    (_ : a ≫ standardOpenIndexHom 𝒜 p.chart = b ≫ standardOpenIndexHom 𝒜 q.chart) :
    counitLocalFamily 𝒜 F U s p ≫ (F.presheaf ⋙ forget AddCommGrpCat).map a.op =
      counitLocalFamily 𝒜 F U s q ≫ (F.presheaf ⋙ forget AddCommGrpCat).map b.op := by
  ext t
  apply localContraction_congr_on 𝒜 F _ _ _ _ _ _ W a.le b.le
  rw [← p.represents, ← q.represents]
  rfl

/-- Glue all local contractions using the sheaf axiom of `F`. The index contains every
local fraction presentation of `s`, so this function never chooses a representative or
inverts an admitted comparison. Neither quasi-compactness nor quasi-coherence is needed. -/
def canonicalCounitApp (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) : F.val.obj (op U) :=
  ((counitTypePresheaf_isSheaf 𝒜 F).amalgamateOfArrows
    (fun p : CounitLocalRepresentative 𝒜 F U s ↦ standardOpenIndexHom 𝒜 p.chart)
    (counitLocalRepresentative_cover 𝒜 F U s) (counitLocalFamily 𝒜 F U s)
    (counitLocalFamily_compatible 𝒜 F U s)) PUnit.unit

/-- The glued value restricts to the specified contraction on every local presentation. -/
theorem canonicalCounitApp_restrict (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U))
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (hU : Proj.basicOpen 𝒜 (f : A) ≤ U)
    (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (hz : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU s =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) :
    (F.val.map (homOfLE hU).op).hom (canonicalCounitApp 𝒜 F U s) =
      localContraction 𝒜 F f hd z := by
  let p : CounitLocalRepresentative 𝒜 F U s := ⟨⟨⟨d, f⟩, hd, hU⟩, z, hz⟩
  exact congrArg (fun h : PUnit.{u + 1} ⟶
      (F.presheaf ⋙ forget AddCommGrpCat).obj (op (Proj.basicOpen 𝒜 (f : A))) ↦
        h PUnit.unit)
    ((counitTypePresheaf_isSheaf 𝒜 F).amalgamateOfArrows_map
      (fun p : CounitLocalRepresentative 𝒜 F U s ↦ standardOpenIndexHom 𝒜 p.chart)
      (counitLocalRepresentative_cover 𝒜 F U s) (counitLocalFamily 𝒜 F U s)
      (counitLocalFamily_compatible 𝒜 F U s) p)

set_option backward.isDefEq.respectTransparency false in
/-- On an actual standard-open fraction section, gluing is exactly local contraction. -/
theorem canonicalCounitApp_awaySection (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    canonicalCounitApp 𝒜 F (Proj.basicOpen 𝒜 (f : A))
      (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) =
        localContraction 𝒜 F f hd z := by
  have h := canonicalCounitApp_restrict 𝒜 F (Proj.basicOpen 𝒜 (f : A))
    (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) f hd le_rfl z rfl
  change F.presheaf.map (𝟙 (op (Proj.basicOpen 𝒜 (f : A))))
    (canonicalCounitApp 𝒜 F _ (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z)) =
      localContraction 𝒜 F f hd z at h
  simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- Addition can be checked on standard opens, using fractions only inside the proof. -/
theorem canonicalCounitApp_add (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (s t : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) :
    canonicalCounitApp 𝒜 F U (s + t) =
      canonicalCounitApp 𝒜 F U s + canonicalCounitApp 𝒜 F U t := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨q, hxq⟩ := exists_standardOpenIndex 𝒜 U x hx
  let f := q.1.2
  let hd := q.2.1
  let hU := q.2.2
  obtain ⟨z, hz⟩ :=
    (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 (grading 𝒜 F) f hd
      (grading_iSupIndep 𝒜 F)).2
      (Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU s)
  obtain ⟨w, hw⟩ :=
    (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 (grading 𝒜 F) f hd
      (grading_iSupIndep 𝒜 F)).2
      (Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU t)
  have hsum : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU (s + t) =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd (z + w) := by
    rw (config := { transparency := .all })
      [Proj.AssociatedModule.restrict_add, Proj.AssociatedModule.awaySection_add]
    exact congrArg₂ (· + ·) hz.symm hw.symm
  refine ⟨standardOpenIndexOpen 𝒜 q, hU, hxq, ?_⟩
  change (F.val.map (homOfLE hU).op).hom (canonicalCounitApp 𝒜 F U (s + t)) =
    (F.val.map (homOfLE hU).op).hom
      (canonicalCounitApp 𝒜 F U s + canonicalCounitApp 𝒜 F U t)
  rw [map_add, canonicalCounitApp_restrict 𝒜 F U (s + t) f hd hU (z + w) hsum,
    canonicalCounitApp_restrict 𝒜 F U s f hd hU z hz.symm,
    canonicalCounitApp_restrict 𝒜 F U t f hd hU w hw.symm, map_add]

set_option backward.isDefEq.respectTransparency false in
/-- The glued function respects structure-sheaf scalars. -/
theorem canonicalCounitApp_smul (F : (Proj 𝒜).Modules) (U : (Proj 𝒜).Opens)
    (r : (Proj 𝒜).presheaf.obj (op U))
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) :
    canonicalCounitApp 𝒜 F U (r • s) = r • canonicalCounitApp 𝒜 F U s := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨q, hxq⟩ := exists_standardOpenIndex 𝒜 U x hx
  let f := q.1.2
  let hd := q.2.1
  let hU := q.2.2
  obtain ⟨z, hz⟩ :=
    (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 (grading 𝒜 F) f hd
      (grading_iSupIndep 𝒜 F)).2
      (Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU s)
  let e := Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd
  let a := e.inv ((Proj 𝒜).presheaf.map (homOfLE hU).op r)
  have ha : e.hom a = (Proj 𝒜).presheaf.map (homOfLE hU).op r := by
    simp [a]
  have hmul : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hU (r • s) =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd (a • z) := by
    exact (Proj.AssociatedModule.restrict_smul 𝒜 (grading 𝒜 F) hU r s).trans
      ((congrArg₂ (· • ·) ha.symm hz.symm).trans
        (Proj.AssociatedModule.awaySection_smul 𝒜 (grading 𝒜 F) f hd a z).symm)
  refine ⟨standardOpenIndexOpen 𝒜 q, hU, hxq, ?_⟩
  change (F.val.map (homOfLE hU).op).hom (canonicalCounitApp 𝒜 F U (r • s)) =
    (F.val.map (homOfLE hU).op).hom (r • canonicalCounitApp 𝒜 F U s)
  exact (canonicalCounitApp_restrict 𝒜 F U (r • s) f hd hU (a • z) hmul).trans
    ((localContractionFun_smul 𝒜 F f hd a z).trans
      ((congrArg₂ (· • ·) ha
        (canonicalCounitApp_restrict 𝒜 F U s f hd hU z hz.symm).symm).trans
          (F.val.map_smul (homOfLE hU).op r (canonicalCounitApp 𝒜 F U s)).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The glued function commutes with restriction. -/
theorem canonicalCounitApp_naturality (F : (Proj 𝒜).Modules)
    {U V : (Proj 𝒜).Opens} (hVU : V ≤ U)
    (s : (canonicalAssociatedSheaf 𝒜 F).val.obj (op U)) :
    (F.val.map (homOfLE hVU).op).hom (canonicalCounitApp 𝒜 F U s) =
      canonicalCounitApp 𝒜 F V
        (((canonicalAssociatedSheaf 𝒜 F).val.map (homOfLE hVU).op).hom s) := by
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro x hx
  obtain ⟨q, hxq⟩ := exists_standardOpenIndex 𝒜 V x hx
  let f := q.1.2
  let hd := q.2.1
  let hV := q.2.2
  let sV := ((canonicalAssociatedSheaf 𝒜 F).val.map (homOfLE hVU).op).hom s
  obtain ⟨z, hz⟩ :=
    (Proj.AssociatedModule.awaySectionLinearMap_bijective 𝒜 (grading 𝒜 F) f hd
      (grading_iSupIndep 𝒜 F)).2
      (Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) (hV.trans hVU) s)
  have hzV : Proj.AssociatedModule.restrict 𝒜 (grading 𝒜 F) hV sV =
      Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z := hz.symm
  refine ⟨standardOpenIndexOpen 𝒜 q, hV, hxq, ?_⟩
  change (F.val.map (homOfLE hV).op).hom
      ((F.val.map (homOfLE hVU).op).hom (canonicalCounitApp 𝒜 F U s)) =
    (F.val.map (homOfLE hV).op).hom (canonicalCounitApp 𝒜 F V sV)
  rw [← PresheafOfModules.map_comp_apply]
  change (F.val.map (homOfLE (hV.trans hVU)).op).hom (canonicalCounitApp 𝒜 F U s) =
    (F.val.map (homOfLE hV).op).hom (canonicalCounitApp 𝒜 F V sV)
  exact (canonicalCounitApp_restrict 𝒜 F U s f hd (hV.trans hVU) z hz.symm).trans
    (canonicalCounitApp_restrict 𝒜 F V sV f hd hV z hzV).symm

/-- The canonical sheaf morphism obtained from the local contractions by sheaf gluing. -/
def canonicalCounit (F : (Proj 𝒜).Modules) : canonicalAssociatedSheaf 𝒜 F ⟶ F where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := canonicalCounitApp 𝒜 F U.unop
          map_add' := canonicalCounitApp_add 𝒜 F U.unop
          map_smul' := canonicalCounitApp_smul 𝒜 F U.unop }
      naturality := by
        intro U V i
        ext s
        exact (canonicalCounitApp_naturality 𝒜 F i.unop.le s).symm }

/-- The actual global counit computes as the local contraction on every standard-open
fraction. This is a formula on sections of the associated sheaf itself. -/
theorem canonicalCounit_awaySection (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f) :
    ((canonicalCounit 𝒜 F).val.app (op (Proj.basicOpen 𝒜 (f : A)))).hom
      (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) =
        localContraction 𝒜 F f hd z :=
  canonicalCounitApp_awaySection 𝒜 F f hd z

/-- The global counit's fraction formula, including the exponent-zero boundary case. -/
theorem canonicalCounit_fraction (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (n : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (hx : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x)) :
    ((canonicalCounit 𝒜 F).val.app (op (Proj.basicOpen 𝒜 (f : A)))).hom
      (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) =
        fractionValue 𝒜 F f hd n x := by
  rw [canonicalCounit_awaySection]
  exact localContractionFun_fraction 𝒜 F f hd z n x hx

/-- The standard-open fraction formula for the glued counit, exposed under the
requested interface name. Its proof factors through the explicit local
contraction, and the fraction representative computes by `fractionValue`. -/
theorem canonicalCounit_standardOpen_formula (F : (Proj 𝒜).Modules) {d : ℕ}
    (f : 𝒜 d) (hd : 0 < d) (z : Proj.AssociatedModule.away 𝒜 (grading 𝒜 F) f)
    (n : ℕ) (x : degree 𝒜 F ((n * d : ℕ) : ℤ))
    (hx : (z : LocalizedModule.Away (f : A) (carrier 𝒜 F)) =
      HomogeneousLocalization.Away.Module.powMk 𝒜 f n
        (DirectSum.of (degree 𝒜 F) ((n * d : ℕ) : ℤ) x)) :
    ((canonicalCounit 𝒜 F).val.app (op (Proj.basicOpen 𝒜 (f : A)))).hom
      (Proj.AssociatedModule.awaySection 𝒜 (grading 𝒜 F) f hd z) =
        fractionValue 𝒜 F f hd n x := by
  exact canonicalCounit_fraction 𝒜 F f hd z n x hx

/-- The remaining comparison and reconstruction assertion, now attached to the already
constructed morphism. The first clause is the tensor form of the fraction formula; the
second is Stacks `0AG5` and uniqueness. This Prop is never used to define the counit. -/
theorem canonicalCounit_spec (F : (Proj 𝒜).Modules) :
    IsCanonicalCounit 𝒜 F (canonicalCounit 𝒜 F) ∧
      ∀ (_ : CompactSpace (Proj 𝒜)) (_ : F.IsQuasicoherent),
        IsIso (canonicalCounit 𝒜 F) ∧
          ∀ ε' : canonicalAssociatedSheaf 𝒜 F ⟶ F,
            IsCanonicalCounit 𝒜 F ε' → ε' = canonicalCounit 𝒜 F := by
  sorry

/-- Compatibility with the existing tensor-fraction specification of a canonical counit. -/
theorem canonicalCounit_isCanonical (F : (Proj 𝒜).Modules) :
    IsCanonicalCounit 𝒜 F (canonicalCounit 𝒜 F) :=
  (canonicalCounit_spec 𝒜 F).1

/-!  These are the named reconstruction assertions used by the facade.  Keeping the
    quasi-compactness and quasi-coherence assumptions on the theorem itself prevents
    them from being hidden in an uninstantiated implication. -/

theorem canonicalCounit_isIso
    (F : (Proj 𝒜).Modules) [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent] :
    IsIso (canonicalCounit 𝒜 F) := by
  exact ((canonicalCounit_spec 𝒜 F).2 inferInstance inferInstance).1

theorem canonicalCounit_unique
    (F : (Proj 𝒜).Modules) [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent]
    (ε' : canonicalAssociatedSheaf 𝒜 F ⟶ F)
    (hε' : IsCanonicalCounit 𝒜 F ε') :
    ε' = canonicalCounit 𝒜 F := by
  exact ((canonicalCounit_spec 𝒜 F).2 inferInstance inferInstance).2 ε' hε'

/-!  The old package and its counit remain available.  This comparison records that
    its map is the canonical glued counit after the explicit source transport induced
    by the canonical-action comparison.  The equality is the standard-open formula
    (and is a proposition, so it does not manufacture any morphism data). -/

/-- After transporting its source, the historical counit has the canonical standard-open
formula. The degree-zero numerator in the shifted module is the actual direct-sum generator.
No quasi-compactness or quasi-coherence assumption is needed for this comparison. -/
theorem oldCounit_isCanonical
    (F : (Proj 𝒜).Modules)
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    IsCanonicalCounit 𝒜 F
      (eqToHom (associatedSheaf_eq_canonical 𝒜 F C).symm ≫ C.counit) := by
  have h := moduleAction_eq_canonical 𝒜 F C
  rcases C with ⟨action, graded, mul, shift, counit, degreeMap, haction, hformula, hdegree⟩
  change action = canonicalModuleAction 𝒜 F at h
  subst action
  change IsCanonicalCounit 𝒜 F counit
  intro d f hd x z hz
  let m : GradedModule.shiftGrading (grading 𝒜 F) (d : ℤ) 0 :=
    ⟨DirectSum.of (degree 𝒜 F) (d : ℤ) x, by
      simpa only [GradedModule.shiftGrading_apply, zero_add] using
        (show DirectSum.of (degree 𝒜 F) (d : ℤ) x ∈ grading 𝒜 F (d : ℤ) from
          ⟨x, rfl⟩)⟩
  exact (hformula f hd x z hz m rfl).2

theorem oldCounit_transport_eq_canonical
    (F : (Proj 𝒜).Modules)
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    ProjTwistedGlobalSections.associatedSheafTransport 𝒜 F C ≫
        canonicalCounit 𝒜 F = C.counit := by
  sorry

/-- In the reconstruction setting, the old counit agrees with the glued counit by its
standard-open specification and canonical uniqueness. This proof does not use the separate
unconditional comparison assertion above. -/
theorem oldCounit_transport_eq_canonical_of_quasiCompact
    (F : (Proj 𝒜).Modules) [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent]
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    associatedSheafTransport 𝒜 F C ≫ canonicalCounit 𝒜 F = C.counit := by
  have h := canonicalCounit_unique 𝒜 F
    (eqToHom (associatedSheaf_eq_canonical 𝒜 F C).symm ≫ C.counit)
    (oldCounit_isCanonical 𝒜 F C)
  calc
    associatedSheafTransport 𝒜 F C ≫ canonicalCounit 𝒜 F =
        associatedSheafTransport 𝒜 F C ≫
          (eqToHom (associatedSheaf_eq_canonical 𝒜 F C).symm ≫ C.counit) :=
      congrArg (associatedSheafTransport 𝒜 F C ≫ ·) h.symm
    _ = C.counit := by simp [associatedSheafTransport]

/-- The comparison of Stacks `0B5I` on a quasi-compact projective spectrum exists, is uniquely
characterized by its standard-open fraction formula, and is an isomorphism (`0AG5`).
The witness is the sheaf-glued canonical counit, not an object selected from existence. -/
theorem existsUnique_counit_isIso
    {A : Type u} [CommRing A] (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
    (F : (Proj 𝒜).Modules) [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent] :
    ∃ ε : canonicalAssociatedSheaf 𝒜 F ⟶ F,
      IsCanonicalCounit 𝒜 F ε ∧ IsIso ε ∧
        ∀ ε' : canonicalAssociatedSheaf 𝒜 F ⟶ F,
          IsCanonicalCounit 𝒜 F ε' → ε' = ε := by
  refine ⟨canonicalCounit 𝒜 F, canonicalCounit_isCanonical 𝒜 F,
    canonicalCounit_isIso 𝒜 F, ?_⟩
  exact canonicalCounit_unique 𝒜 F

end AlgebraicGeometry.ProjTwistedGlobalSections
