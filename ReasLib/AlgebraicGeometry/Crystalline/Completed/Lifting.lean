module

public import ReasLib.RingTheory.Smooth.StrongLifting
public import ReasLib.RingTheory.DividedPowers.LocallyNilpotent
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.EnvelopeConnection
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.BaseChange
public import Mathlib.CategoryTheory.Equivalence

@[expose] public section

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory DPPolynomial.DeRham
open AlgebraicGeometry.Scheme.Crystalline
open scoped TensorProduct

universe u

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Lifting

variable (p : ℕ) [Fact p.Prime]
variable {A C P : Type u} [CommRing A] [CommRing C] [CommRing P]
variable [Algebra A C] [Algebra A P]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (π : P →ₐ[A] C) (hπ : Function.Surjective π)
variable {J : Ideal P} (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = ⊥) (hpnil : IsNilpotent (p : C))
variable {hIJ : Ideal.map (algebraMap A P) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A P) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A P) hIJ E)

/-- Completed pullback of a connection to a specified compatible polynomial envelope. -/
def polynomialConnection (M : ModuleCat.{u} (Envelope.ring p E))
    (conn : Envelope.connectionType p E M)
    {ι : Type u} (π₀ : MvPolynomial ι A →ₐ[A] C) (hπ₀ : Function.Surjective π₀)
    {J₀ : Ideal (MvPolynomial ι A)} (hJ₀ : J₀ = RingHom.ker π₀.toRingHom)
    {hIJ₀ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J₀}
    (E₀ : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J₀ hIJ₀)
    (hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ₀ E₀)
    (φ : Envelope.ring p E →+* Envelope.ring p E₀)
    (hbase : φ.comp (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
      (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).base.toRingHom)
    (hDP : (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE).IsDPMorphism
      (Envelope.completionPowers p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀) φ) : Envelope.connectionType p E₀
      (Connection.Adic.completedScalarExtension φ p M) :=
  Connection.Adic.baseChange
    (E.toD.comp (algebraMap A P)) (E₀.toD.comp (algebraMap A (MvPolynomial ι A)))
    E.D.dividedPowers E₀.D.dividedPowers p
    (Envelope.quotientNilpotent p γ π hπ hJ hIC hpnil E hE) (Envelope.quotientNilpotent p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀)
    (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE) (Envelope.completionPowers p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀)
    (Envelope.completionPowers_extends p γ π hπ hJ hIC hpnil E hE) (Envelope.completionPowers_extends p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀)
    φ ((congrArg φ.comp (Envelope.baseMap_eq p γ π hπ hJ hIC hpnil E hE)).symm.trans
      (hbase.trans (Envelope.baseMap_eq p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀))) hDP M conn

/-- A connection is quasi-nilpotent if every compatible polynomial-envelope pullback is coordinatewise topologically quasi-nilpotent. -/
def IsQuasiNilpotent (M : ModuleCat.{u} (Envelope.ring p E))
    (conn : Envelope.connectionType p E M) : Prop :=
  ∀ {ι : Type u} (π₀ : MvPolynomial ι A →ₐ[A] C) (hπ₀ : Function.Surjective π₀)
    {J₀ : Ideal (MvPolynomial ι A)} (hJ₀ : J₀ = RingHom.ker π₀.toRingHom)
    {hIJ₀ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J₀}
    (E₀ : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J₀ hIJ₀)
    (hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ₀ E₀),
    ∀ (φ : Envelope.ring p E →+* Envelope.ring p E₀)
    (hbase : φ.comp (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
      (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).base.toRingHom)
    (hDP : (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE).IsDPMorphism
      (Envelope.completionPowers p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀) φ), ∀ (hquot : (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).toC.comp φ =
      (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).toC),
      -- Local instance justification (noncanonical choice): polynomial coordinates use the structural map of this test envelope.
      letI := DividedPowerEnvelope.Coordinates.baseAlgebra E₀
      Connection.Adic.IsTopologicallyQuasiNilpotent
      (polynomialConnection p γ π hπ hJ hIC hpnil E hE M conn π₀ hπ₀ hJ₀ E₀ hE₀ φ hbase hDP)
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p : Envelope.ring p E₀)))
      (DividedPowerEnvelope.Coordinates.completedCoord E₀ hE₀ p)

/-- Universal quasi-nilpotence implies quasi-nilpotence on each specified compatible polynomial test. -/
theorem isQuasiNilpotent_test (M : ModuleCat.{u} (Envelope.ring p E))
    (conn : Envelope.connectionType p E M) (hqn : IsQuasiNilpotent p γ π hπ hJ hIC hpnil E hE M conn)
    {ι : Type u} (π₀ : MvPolynomial ι A →ₐ[A] C) (hπ₀ : Function.Surjective π₀)
    {J₀ : Ideal (MvPolynomial ι A)} (hJ₀ : J₀ = RingHom.ker π₀.toRingHom)
    {hIJ₀ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J₀}
    (E₀ : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J₀ hIJ₀)
    (hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ₀ E₀)
    (φ : Envelope.ring p E →+* Envelope.ring p E₀)
    (hbase : φ.comp (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
      (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).base.toRingHom)
    (hDP : (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE).IsDPMorphism
      (Envelope.completionPowers p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀) φ) (hquot : (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).toC.comp φ =
      (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).toC) :
    -- Local instance justification (noncanonical choice): polynomial coordinates use the structural map of this test envelope.
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E₀
    Connection.Adic.IsTopologicallyQuasiNilpotent
      (polynomialConnection p γ π hπ hJ hIC hpnil E hE M conn π₀ hπ₀ hJ₀ E₀ hE₀ φ hbase hDP)
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton (p : Envelope.ring p E₀)))
      (DividedPowerEnvelope.Coordinates.completedCoord E₀ hE₀ p) := sorry

/-- The polynomial test presentation has one variable for every element of the fibre.
In particular this construction does not assume a finite set of algebra generators. -/
def polynomialPresentation : MvPolynomial C A →ₐ[A] C :=
  MvPolynomial.aeval (fun c : C ↦ c)

/-- Evaluation of the variable indexed by `c` recovers `c`. -/
@[simp] theorem polynomialPresentation_X (c : C) :
    polynomialPresentation (A := A) (MvPolynomial.X c) = c := by
  simp [polynomialPresentation]

/-- The arbitrary-variable test presentation is surjective. -/
theorem polynomialPresentation_surjective :
    Function.Surjective (polynomialPresentation (A := A) (C := C)) := by
  intro c
  exact ⟨MvPolynomial.X c, polynomialPresentation_X c⟩

/-- The base ideal maps into the kernel of the explicit test presentation. -/
theorem polynomialPresentation_ideal (hIC : Ideal.map (algebraMap A C) I = ⊥) :
    Ideal.map (algebraMap A (MvPolynomial C A)) I ≤
      RingHom.ker (polynomialPresentation (A := A) (C := C)).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change polynomialPresentation (A := A) (C := C) (algebraMap A (MvPolynomial C A) a) = 0
  rw [AlgHom.commutes]
  exact Ideal.mem_bot.mp (hIC ▸ Ideal.mem_map_of_mem (algebraMap A C) ha)

/-- The polynomial test envelope is the explicit saturated-quotient construction.
No object is selected from `existsUniversal`. -/
def polynomialTestEnvelope :=
  DividedPowerEnvelope.canonical γ (algebraMap A (MvPolynomial C A))
    (RingHom.ker (polynomialPresentation (A := A) (C := C)).toRingHom)
    (polynomialPresentation_ideal hIC)

/-- The constructed test envelope is universal for its arbitrary-variable presentation. -/
theorem polynomialTestEnvelope_isUniversal :
    DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial C A))
      (polynomialPresentation_ideal hIC) (polynomialTestEnvelope γ hIC) :=
  DividedPowerEnvelope.canonical_isUniversal _ _ _ _

/-- Strong lifting applies to a specified surjection, using its actual kernel. -/
theorem strongLifting_lift_surjection
    {A P B C : Type u} [CommRing A] [CommRing P] [CommRing B] [CommRing C]
    [Algebra A P] [Algebra A B] [Algebra A C] [Algebra.HasStrongLifting A P]
    (q : B →ₐ[A] C) (hq : Function.Surjective q)
    (hker : (RingHom.ker q.toRingHom).IsLocallyNilpotent) (f : P →ₐ[A] C) :
    ∃ g : P →ₐ[A] B, q.comp g = f := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hq
  obtain ⟨g, hg⟩ := Algebra.HasStrongLifting.exists_lift
    (RingHom.ker q.toRingHom) hker (e.symm.toAlgHom.comp f)
  refine ⟨g, ?_⟩
  ext x
  have hx := congrArg e (AlgHom.congr_fun hg x)
  change e (Ideal.Quotient.mk _ (g x)) = e (e.symm (f x)) at hx
  rw [AlgEquiv.apply_symm_apply] at hx
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hq (g x)).symm.trans hx

/-- Strong lifting gives a lift into a complete PD thickening. The proof lifts first to
a stable quotient and then successively along the quotient-power tower; its inverse limit
is taken only after the transition compatibilities have been proved. -/
theorem strongLifting_lift_complete
    (p : ℕ) [Fact p.Prime]
    {A P R C : Type u} [CommRing A] [CommRing P] [CommRing R] [CommRing C]
    [Algebra A P] [Algebra A R] [Algebra A C] [Algebra.HasStrongLifting A P]
    [IsAdicComplete (Ideal.span {(p : R)}) R]
    {K : Ideal R} (δ : DividedPowers K)
    (q : R →ₐ[A] C) (hq : Function.Surjective q) (hker : RingHom.ker q.toRingHom = K)
    (hp : IsNilpotent (p : C)) (f : P →ₐ[A] C) :
    ∃ g : P →ₐ[A] R, q.comp g = f := by
  classical
  obtain ⟨N, hN⟩ := hp
  let L : Ideal R := Ideal.span {(p : R)}
  have hLK : L ^ N ≤ K := by
    rw [← hker, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    simpa only [map_pow, map_natCast] using hN
  have hpow (n : ℕ) : L ^ (n + 2 * N) ≤ K :=
    (Ideal.pow_le_pow_right (by omega : N ≤ n + 2 * N)).trans hLK
  let Q (n : ℕ) := R ⧸ L ^ (n + 2 * N)
  let qn (n : ℕ) : Q n →ₐ[A] C :=
    Ideal.Quotient.liftₐ _ q (fun x hx ↦ by
      exact RingHom.mem_ker.mp (hker ▸ hpow n hx))
  have hqn (n : ℕ) : Function.Surjective (qn n) := by
    intro c
    obtain ⟨r, rfl⟩ := hq c
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hnil (n : ℕ) : (K.map (Ideal.Quotient.mk (L ^ (n + 2 * N)))).IsLocallyNilpotent := by
    let δn := DividedPowers.Quotient.dividedPowers δ
      (DividedPowers.isStableUnderPowers_principal δ (p : R) N hLK n)
    apply DividedPowers.isLocallyNilpotent_of_isNilpotent_natCast (p := p) δn
    refine ⟨n + 2 * N, ?_⟩
    change Ideal.Quotient.mk (L ^ (n + 2 * N)) ((p : R) ^ (n + 2 * N)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)
  have hker0 : (RingHom.ker (qn 0).toRingHom).IsLocallyNilpotent := by
    rw [Ideal.isLocallyNilpotent_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr : r ∈ K := hker ▸ (show r ∈ RingHom.ker q.toRingHom from hz)
    exact (Ideal.isLocallyNilpotent_iff _).mp (hnil 0) _ (Ideal.mem_map_of_mem _ hr)
  let step (n : ℕ) : Q (n + 1) →ₐ[A] Q n :=
    Ideal.Quotient.factorₐ A (Ideal.pow_le_pow_right (by omega))
  have hstep_surj (n : ℕ) : Function.Surjective (step n) := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk _ r, rfl⟩
  have hstep_nil (n : ℕ) : (RingHom.ker (step n).toRingHom).IsLocallyNilpotent := by
    rw [Ideal.isLocallyNilpotent_iff]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hr : r ∈ L ^ (n + 2 * N) := Ideal.Quotient.eq_zero_iff_mem.mp hz
    exact (Ideal.isLocallyNilpotent_iff _).mp (hnil (n + 1)) _
      (Ideal.mem_map_of_mem _ (hpow n hr))
  obtain ⟨g₀, hg₀⟩ := strongLifting_lift_surjection (qn 0) (hqn 0) hker0 f
  have hnext (n : ℕ) (g : P →ₐ[A] Q n) :
      ∃ g' : P →ₐ[A] Q (n + 1), (step n).comp g' = g :=
    strongLifting_lift_surjection (step n) (hstep_surj n) (hstep_nil n) g
  choose next hnext using hnext
  let gs : (n : ℕ) → P →ₐ[A] Q n :=
    fun n ↦ Nat.rec g₀ (fun n g ↦ next n g) n
  have hgs (n : ℕ) : (step n).comp (gs (n + 1)) = gs n := hnext n (gs n)
  have ha : StrictMono (fun n : ℕ ↦ n + 2 * N) := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hgs' {n : ℕ} :
      (Ideal.Quotient.factorPow L (ha.monotone n.le_succ)).comp (gs (n + 1)).toRingHom =
        (gs n).toRingHom := congrArg AlgHom.toRingHom (hgs n)
  let b : P →+* R := IsAdicComplete.StrictMono.liftRingHom L ha
    (fun n ↦ (gs n).toRingHom) hgs'
  have hb (n : ℕ) (x : P) : Ideal.Quotient.mk (L ^ (n + 2 * N)) (b x) = gs n x :=
    IsAdicComplete.StrictMono.mk_liftRingHom L ha (fun n ↦ (gs n).toRingHom) hgs' x
  have hbA : b.comp (algebraMap A P) = algebraMap A R := by
    apply DFunLike.coe_injective
    apply IsHausdorff.StrictMono.funext' L ha
    intro n a
    change Ideal.Quotient.mk _ (b (algebraMap A P a)) =
      Ideal.Quotient.mk _ (algebraMap A R a)
    rw [hb]
    exact (gs n).commutes a
  let g : P →ₐ[A] R := { b with commutes' := RingHom.congr_fun hbA }
  refine ⟨g, ?_⟩
  ext x
  calc
    q (g x) = qn 0 (Ideal.Quotient.mk (L ^ (0 + 2 * N)) (b x)) := rfl
    _ = qn 0 (gs 0 x) := congrArg (qn 0) (hb 0 x)
    _ = f x := AlgHom.congr_fun hg₀ x

/-- The image ideal used for completed divided powers is exactly the fibre kernel. -/
theorem completionPowers_kernel :
    RingHom.ker (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).toC =
      Ideal.map (algebraMap E.D (Envelope.ring p E)) E.D.ideal := by
  rw [(Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).kernel_eq]
  symm
  exact AdicCompletion.map_eq_ker_toQuotient _ _ (Submodule.fg_span_singleton _) _ _

private theorem toBot_isDPMorphism
    {R S : Type u} [CommRing R] [CommRing S] {K : Ideal R}
    (δ : DividedPowers K) (q : R →+* S) (hq : K ≤ RingHom.ker q) :
    DividedPowers.IsDPMorphism δ (dividedPowersBot S) q := by
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    exact hq
  · intro n hn x hx
    rw [RingHom.mem_ker.mp (hq hx), (dividedPowersBot S).dpow_eval_zero hn,
      RingHom.mem_ker.mp (hq (δ.dpow_mem hn hx))]

/-- Strong lifting supplies a compatible comparison with the specified, explicitly
constructed test envelope by lifting over stable PD quotients and completing the envelope map. -/
theorem polynomialTestComparison_exists [Algebra.HasStrongLifting A P] :
    let π₀ := polynomialPresentation (A := A) (C := C)
    let hπ₀ := polynomialPresentation_surjective (A := A) (C := C)
    let E₀ := polynomialTestEnvelope γ hIC
    let hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial C A))
        (polynomialPresentation_ideal hIC) E₀ := polynomialTestEnvelope_isUniversal γ hIC
    ∃ φ : Envelope.ring p E →+* Envelope.ring p E₀,
      φ.comp (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
          (Envelope.envelopeObject p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀).base.toRingHom ∧
      (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE).IsDPMorphism
          (Envelope.completionPowers p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀) φ ∧
      (Envelope.envelopeObject p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀).toC.comp φ =
          (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).toC := by
  dsimp only
  let π₀ := polynomialPresentation (A := A) (C := C)
  let hπ₀ := polynomialPresentation_surjective (A := A) (C := C)
  let E₀ := polynomialTestEnvelope γ hIC
  let hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial C A))
      (polynomialPresentation_ideal hIC) E₀ := polynomialTestEnvelope_isUniversal γ hIC
  let X₀ := Envelope.envelopeObject p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀
  let X := Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE
  let δ₀ := Envelope.completionPowers p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀
  let T₀ := DividedPowerRing.of (Envelope.ring p E₀)
    (Ideal.map (algebraMap E₀.D (Envelope.ring p E₀)) E₀.D.ideal) δ₀
  letI : Algebra A T₀ := X₀.base.toRingHom.toAlgebra
  letI : IsAdicComplete (Ideal.span {(p : T₀)}) T₀ := X₀.complete
  let q₀ : T₀ →ₐ[A] C := { X₀.toC with commutes' := RingHom.congr_fun X₀.commutative }
  have hk₀ : RingHom.ker q₀.toRingHom = T₀.ideal :=
    completionPowers_kernel p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀
  obtain ⟨β, hβ⟩ := strongLifting_lift_complete p (R := T₀) δ₀ q₀ X₀.surjective hk₀ hpnil π
  have hβJ : Ideal.map β.toRingHom J ≤ T₀.ideal := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change β x ∈ T₀.ideal
    rw [← hk₀, RingHom.mem_ker]
    have hxJ : x ∈ RingHom.ker π.toRingHom := hJ ▸ hx
    exact (AlgHom.congr_fun hβ x).trans (RingHom.mem_ker.mp hxJ)
  have hbase₀ : DividedPowers.IsDPMorphism γ δ₀ X₀.base.toRingHom := by
    rw [Envelope.baseMap_eq, ← E₀.base_toD]
    exact (Envelope.completionPowers_extends p γ π₀ hπ₀ rfl hIC hpnil E₀ hE₀).comp _
      E₀.base.isDPMorphism
  have hβA : β.toRingHom.comp (algebraMap A P) = X₀.base.toRingHom := by
    ext a
    exact β.commutes a
  have hβDP : DividedPowers.IsDPMorphism γ δ₀ (β.toRingHom.comp (algebraMap A P)) := by
    rw [hβA]
    exact hbase₀
  obtain ⟨ψ, hψ, _⟩ := hE (T := T₀) β.toRingHom hβDP hβJ
  let φ := DividedPowers.PAdic.CompletionMap.extend (R := T₀) p ψ.toRingHom
  have hφ : φ.comp (algebraMap E.D (Envelope.ring p E)) = ψ.toRingHom :=
    DividedPowers.PAdic.CompletionMap.extend_comp (R := T₀) p ψ.toRingHom
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [Envelope.baseMap_eq, ← RingHom.comp_assoc, hφ,
      ← RingHom.comp_assoc, hψ]
    exact hβA
  · apply DividedPowers.IsDPMorphism.of_comp E.D.dividedPowers
      (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE) δ₀
      (algebraMap E.D (Envelope.ring p E)) φ rfl
      (Envelope.completionPowers_extends p γ π hπ hJ hIC hpnil E hE)
    rw [hφ]
    exact ψ.isDPMorphism
  · apply DividedPowers.PAdic.CompletionMap.hom_ext p hpnil
    rw [RingHom.comp_assoc, hφ]
    have hsource : X.toC.comp (algebraMap E.D (Envelope.ring p E)) =
        DividedPowers.PAdic.envelopeToC π.toRingHom hπ hJ E hE :=
      DividedPowers.PAdic.envelopeCompletionToC_comp_algebraMap p π.toRingHom hπ hJ E hE _ _ _
    rw [hsource]
    have hq₀ : DividedPowers.IsDPMorphism δ₀ (dividedPowersBot C) X₀.toC :=
      toBot_isDPMorphism δ₀ X₀.toC hk₀.symm.le
    have hq : DividedPowers.IsDPMorphism E.D.dividedPowers (dividedPowersBot C)
        (DividedPowers.PAdic.envelopeToC π.toRingHom hπ hJ E hE) :=
      toBot_isDPMorphism _ _ (DividedPowers.PAdic.envelopeToC_ideal π.toRingHom hπ hJ E hE)
    have hc : (X₀.toC.comp ψ.toRingHom).comp E.toD = π.toRingHom := by
      rw [RingHom.comp_assoc, hψ]
      exact congrArg AlgHom.toRingHom hβ
    have heq := (hE (T := DividedPowerRing.of C ⊥ (dividedPowersBot C)) π.toRingHom
      (DividedPowers.PAdic.envelopePresentationToC_isDPMorphism π.toRingHom hJ hIJ)
      (DividedPowers.PAdic.envelopePresentationToC_ideal π.toRingHom hJ)).unique
      (y₁ := (DividedPowers.DPMorphism.mk' (hq₀.comp _ ψ.isDPMorphism) :
        E.D ⟶ DividedPowerRing.of C ⊥ (dividedPowersBot C)))
      (y₂ := DividedPowers.DPMorphism.mk' hq) hc
      (DividedPowers.PAdic.envelopeToC_comp π.toRingHom hπ hJ E hE)
    exact congrArg DividedPowers.DPMorphism.toRingHom heq

/-- Strong lifting guarantees a compatible polynomial presentation and completed divided-power comparison. -/
theorem polynomialTest_exists [Algebra.HasStrongLifting A P] :
    ∃ (ι : Type u) (π₀ : MvPolynomial ι A →ₐ[A] C) (hπ₀ : Function.Surjective π₀)
      (J₀ : Ideal (MvPolynomial ι A)) (hJ₀ : J₀ = RingHom.ker π₀.toRingHom)
      (hIJ₀ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J₀)
      (E₀ : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J₀ hIJ₀)
      (hE₀ : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ₀ E₀)
      (φ : Envelope.ring p E →+* Envelope.ring p E₀),
      φ.comp (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
          (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).base.toRingHom ∧
      (Envelope.completionPowers p γ π hπ hJ hIC hpnil E hE).IsDPMorphism
          (Envelope.completionPowers p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀) φ ∧
      (Envelope.envelopeObject p γ π₀ hπ₀ hJ₀ hIC hpnil E₀ hE₀).toC.comp φ =
          (Envelope.envelopeObject p γ π hπ hJ hIC hpnil E hE).toC := by
  obtain ⟨φ, hφ⟩ := polynomialTestComparison_exists p γ π hπ hJ hIC hpnil E hE
  exact ⟨C, polynomialPresentation, polynomialPresentation_surjective, _, rfl,
    polynomialPresentation_ideal hIC, polynomialTestEnvelope γ hIC,
    polynomialTestEnvelope_isUniversal γ hIC, φ, hφ⟩

/-- Complete intrinsically integrable connections satisfying all compatible polynomial tests, with horizontal morphisms. -/
def pairCategory : Cat :=
  -- Local instance justification (noncanonical choice): relative forms use the structural map of this explicit envelope.
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  ⟨(Σ M : ModuleCat.{u} (Envelope.ring p E),
      {conn : Envelope.connectionType p E M //
        IsAdicComplete (Ideal.span {(p : Envelope.ring p E)}) M ∧
        Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p conn ∧
        IsQuasiNilpotent p γ π hπ hJ hIC hpnil E hE M conn}),
    { Hom := fun M N ↦ Connection.Adic.Hom M.2.val N.2.val
      id := fun M ↦ Connection.Adic.Hom.id M.2.val
      comp := fun f g ↦ Connection.Adic.Hom.comp f g
      id_comp := Connection.Adic.Hom.id_comp
      comp_id := Connection.Adic.Hom.comp_id
      assoc := Connection.Adic.Hom.assoc }⟩

/-- Construct a connection object from its coefficients, connection, completeness, curvature, and universal test laws. -/
def pairOf (M : ModuleCat.{u} (Envelope.ring p E)) (conn : Envelope.connectionType p E M)
    (hcomplete : IsAdicComplete (Ideal.span {(p : Envelope.ring p E)}) M)
    (hintegrable :
      -- Local instance justification (noncanonical choice): relative forms use the structural map of this explicit envelope.
      letI := (E.toD.comp (algebraMap A P)).toAlgebra
      Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p conn)
    (hqn : IsQuasiNilpotent p γ π hπ hJ hIC hpnil E hE M conn) : pairCategory p γ π hπ hJ hIC hpnil E hE :=
  ⟨M, conn, hcomplete, hintegrable, hqn⟩

/-- Connection objects have complete coefficients, the completed Leibniz law, zero curvature, and universal polynomial quasi-nilpotence. -/
theorem pairCategory_spec (V : pairCategory p γ π hπ hJ hIC hpnil E hE) :
    -- Local instance justification (noncanonical choice): relative forms use the structural map of this explicit envelope.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    IsAdicComplete (Ideal.span {(p : Envelope.ring p E)}) V.1 ∧
    (∀ (r : Envelope.ring p E) (m : V.1), V.2.val.toAddMonoidHom (r • m) =
      r • V.2.val.toAddMonoidHom m +
        AdicCompletion.of (Ideal.span {(p : Envelope.ring p E)}) _
          (m ⊗ₜ[Envelope.ring p E] completedDerivation A E.D E.D.dividedPowers p r)) ∧
    Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p V.2.val ∧
    IsQuasiNilpotent p γ π hπ hJ hIC hpnil E hE V.1 V.2.val := sorry

variable {X : Scheme.{u}} (IS : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (IS.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ IS.subscheme) (eX : Spec (.of C) ≅ X)
variable (heX : eX.hom ≫ x₀ ≫ IS.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))
variable (hI : IS = DividedPowers.affineIdeal (I := I))
variable (hγ : DividedPowers.IsDPMorphism γ
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (F : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀)

variable [IsCrystal F] [IsLocallyQuasiCoherent F]

/-- Crystalline pullback to every compatible polynomial envelope gives a topologically quasi-nilpotent connection. -/
theorem connection_isQuasiNilpotent :
    IsQuasiNilpotent p γ π hπ hJ hIC hpnil E hE (Envelope.coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
      (Envelope.connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) := sorry

/-- Quasi-coherent crystals are crystalline modules with the crystal and local quasi-coherence properties. -/
abbrev quasiCoherentCrystals :=
  ObjectProperty.FullSubcategory (fun F : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀ ↦
    IsCrystal F ∧ IsLocallyQuasiCoherent F)

/-- The connection object of a crystal uses its actual inverse-limit coefficients and canonical differential. -/
private def crystalPair (F : quasiCoherentCrystals IS γS hc x₀) : pairCategory p γ π hπ hJ hIC hpnil E hE :=
  -- Local instance justification (proof-local temporary data): the full-subcategory predicate supplies the crystal law for this evaluation.
  letI : IsCrystal F.obj := F.property.1
  -- Local instance justification (proof-local temporary data): the full-subcategory predicate supplies quasi-coherence for this evaluation.
  letI : IsLocallyQuasiCoherent F.obj := F.property.2
  pairOf p γ π hπ hJ hIC hpnil E hE (Envelope.coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)
    (Envelope.connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)
    (Envelope.coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)
    (Envelope.connection_isIntegrable p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)
    (connection_isQuasiNilpotent p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj)

/-- Quasi-coherent crystals map to their canonical complete integrable universally quasi-nilpotent envelope connections. -/
def toConnectionPairs :
    quasiCoherentCrystals IS γS hc x₀ ⥤ pairCategory p γ π hπ hJ hIC hpnil E hE where
  obj F := crystalPair p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
  map {F G} φ :=
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own crystal law.
    letI : IsCrystal F.obj := F.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent F.obj := F.property.2
    -- Local instance justification (proof-local temporary data): the bundled crystal G supplies its own crystal law.
    letI : IsCrystal G.obj := G.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal G supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent G.obj := G.property.2
    Envelope.connectionMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj φ.hom
  map_id F :=
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own crystal law.
    letI : IsCrystal F.obj := F.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent F.obj := F.property.2
    Envelope.connectionMap_id p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj
  map_comp {F G H} φ ψ :=
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own crystal law.
    letI : IsCrystal F.obj := F.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal F supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent F.obj := F.property.2
    -- Local instance justification (proof-local temporary data): the bundled crystal G supplies its own crystal law.
    letI : IsCrystal G.obj := G.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal G supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent G.obj := G.property.2
    -- Local instance justification (proof-local temporary data): the bundled crystal H supplies its own crystal law.
    letI : IsCrystal H.obj := H.property.1
    -- Local instance justification (proof-local temporary data): the bundled crystal H supplies its own local quasi-coherence law.
    letI : IsLocallyQuasiCoherent H.obj := H.property.2
    Envelope.connectionMap_comp p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj φ.hom ψ.hom

/-- The functor returns precisely the inverse-limit coefficient module and its canonical completed connection. -/
theorem toConnectionPairs_obj_spec
    (F : quasiCoherentCrystals IS γS hc x₀) :
    -- Local instance justification (proof-local temporary data): the object carries its crystal law in the full-subcategory predicate.
    letI : IsCrystal F.obj := F.property.1
    -- Local instance justification (proof-local temporary data): the object carries quasi-coherence in the full-subcategory predicate.
    letI : IsLocallyQuasiCoherent F.obj := F.property.2
    ((toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).obj F).1 = Envelope.coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj ∧
      ((toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).obj F).2.val = Envelope.connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F.obj := sorry

/-- Strong lifting makes the canonical crystalline connection functor faithful. -/
instance toConnectionPairs_faithful [Algebra.HasStrongLifting A P] :
    (toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).Faithful := sorry

/-- Horizontal maps for universally quasi-nilpotent connections descend uniquely to crystalline module morphisms. -/
instance toConnectionPairs_full [Algebra.HasStrongLifting A P] :
    (toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).Full := sorry

/-- Every complete integrable universally quasi-nilpotent envelope connection comes from a quasi-coherent crystal. -/
instance toConnectionPairs_essSurj [Algebra.HasStrongLifting A P] :
    (toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).EssSurj := sorry

/-- A strong-lifting algebra presentation identifies quasi-coherent crystals with complete integrable universally quasi-nilpotent envelope connections. -/
instance toConnectionPairs_isEquivalence [Algebra.HasStrongLifting A P] :
    (toConnectionPairs p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).IsEquivalence :=
  { faithful := toConnectionPairs_faithful p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ
    full := toConnectionPairs_full p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ
    essSurj := toConnectionPairs_essSurj p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ }

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Lifting
