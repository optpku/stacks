module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.RingTheory.DividedPowers.SquaredOrigin.Envelope
public import ReasLib.AlgebraicGeometry.DividedPowers.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.RingedMorphism
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Geometry
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DividedPowers Opposite
open AlgebraicGeometry.Scheme.Crystalline

namespace Crystalline.SquaredOrigin

/-- The spectrum of the ring of `p`-adic integers. -/
abbrev baseScheme (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of ℤ_[p])

/-- The affine scheme defined by the square of the origin ideal in two variables. -/
abbrev affineScheme (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (coordinateRing p))

/-- The prime-local structure morphism of the spectrum of the `p`-adic integers. -/
def baseStructure (p : ℕ) [Fact p.Prime] :
    baseScheme p ⟶ Spec (CommRingCat.of (ULift.{0} (Int.LocalizationAtPrime p))) :=
  Spec.map (CommRingCat.ofHom ((PadicInt.fromLocalization p).comp
    (ULift.ringEquiv : ULift.{0} (Int.LocalizationAtPrime p) ≃+* Int.LocalizationAtPrime p).toRingHom))

/-- The affine ideal sheaf of the prime ideal is quasi-coherent. -/
theorem baseIdeal_quasiCoherent (p : ℕ) [Fact p.Prime] :
    (DividedPowers.affineIdeal (I := padicIdeal p)).toModule.IsQuasicoherent := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient morphism from the squared origin annihilates the prime ideal sheaf. -/
theorem sourceToClosed_factorCondition (p : ℕ) [Fact p.Prime] :
    DividedPowers.affineIdeal (I := padicIdeal p) ≤
      (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (coordinateRing p)))).ker := by
  apply Scheme.IdealSheafData.le_of_isAffine
  rw [Scheme.Hom.ker_apply]
  simp only [DividedPowers.affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal,
    CategoryTheory.homOfLE_refl]
  intro a ha
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing p))).hom).1
  change ((Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (coordinateRing p)))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing p))).hom) a = _
  rw [Scheme.ΓSpecIso_naturality]
  change algebraMap ℤ_[p] (coordinateRing p)
    ((Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).hom.hom a) =
      (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing p))).hom.hom 0
  rw [map_zero]
  have ha' : (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).hom.hom a ∈ padicIdeal p := by
    simpa using ha
  have h := Ideal.mem_map_of_mem (algebraMap ℤ_[p] (coordinateRing p)) ha'
  rw [coordinate_prime_bot] at h
  exact h

/-- The coefficient morphism factored through the closed fibre of the prime ideal. -/
def sourceToClosed (p : ℕ) [Fact p.Prime] :
    affineScheme p ⟶ (DividedPowers.affineIdeal (I := padicIdeal p)).subscheme :=
  (Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (coordinateRing p)))).toImage ≫
    Scheme.IdealSheafData.inclusion (sourceToClosed_factorCondition p)

/-- The closed-fibre factorization recovers the coefficient morphism. -/
theorem sourceToClosed_comp (p : ℕ) [Fact p.Prime] :
    sourceToClosed p ≫ (DividedPowers.affineIdeal (I := padicIdeal p)).subschemeι =
      Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] (coordinateRing p))) := by
  simp only [sourceToClosed, Category.assoc,
    Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]

/-- The prime is nilpotent on every affine open of the squared origin. -/
theorem affine_p_nilpotent (p : ℕ) [Fact p.Prime] (U : (affineScheme p).affineOpens) :
    IsNilpotent (p : Γ(affineScheme p, U)) := by
  let f : coordinateRing p →+* Γ(affineScheme p, U) :=
    ((affineScheme p).presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing p))).inv.hom
  simpa only [map_natCast] using (coordinate_p_nilpotent p).map f

/-- The crystalline base of the squared origin over the canonical `p`-adic divided powers. -/
def canonicalBase (p : ℕ) [Fact p.Prime] : Base.{0} p :=
  Base.mk (p := p) (baseScheme p) (DividedPowers.affineIdeal (I := padicIdeal p))
    (baseIdeal_quasiCoherent p) (DividedPowers.affine (PadicInt.dividedPowers p))
    (DividedPowers.affine_compatible (PadicInt.dividedPowers p))
    (baseStructure p) (affineScheme p) (sourceToClosed p) (affine_p_nilpotent p)

set_option backward.isDefEq.respectTransparency false in
/-- Global affine sections of the canonical base recover the `p`-adic divided powers. -/
theorem canonicalBase_dividedPowersCompatible (p : ℕ) [Fact p.Prime] :
    IsDPMorphism (PadicInt.dividedPowers p)
      ((canonicalBase p).dividedPowers ⟨⊤, isAffineOpen_top (baseScheme p)⟩)
      (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).inv.hom := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).inv.hom a ∈
      (DividedPowers.affineIdeal (I := padicIdeal p)).ideal
        ⟨⊤, isAffineOpen_top (baseScheme p)⟩
    simpa [DividedPowers.affineIdeal] using ha
  · intro n a ha
    have hmem : (Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).inv.hom a ∈
        (DividedPowers.affineIdeal (I := padicIdeal p)).ideal
          ⟨⊤, isAffineOpen_top (baseScheme p)⟩ := by
      simpa [DividedPowers.affineIdeal] using ha
    apply Subtype.ext
    funext x
    change (DividedPowers.affineDpow (PadicInt.dividedPowers p)
      ⟨⊤, isAffineOpen_top (baseScheme p)⟩ n
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ_[p])).inv.hom a)).1 x = _
    rw [DividedPowers.affineDpow_apply _ _ _ _ hmem]
    exact (DividedPowers.localization_isDPMorphism (PadicInt.dividedPowers p)
      x.1.asIdeal.primeCompl (StructureSheaf.Localizations ℤ_[p] x.1)).dpow_comp a ha

/-- The geometric Frobenius of the squared origin is the spectrum of its `p`th-power map. -/
def sourceFrobenius (p : ℕ) [Fact p.Prime] : affineScheme p ⟶ affineScheme p :=
  Spec.map (CommRingCat.ofHom
    (Ideal.quotientMap (coordinateIdeal p) (frobenius (MvPolynomial Coord (ZMod p)) p)
      (fun a ha ↦ (coordinateIdeal p).pow_mem_of_mem ha p (Fact.out : p.Prime).pos)))

set_option backward.isDefEq.respectTransparency false in
/-- Geometric Frobenius is compatible with the identity divided-power base morphism. -/
theorem sourceFrobenius_over (p : ℕ) [Fact p.Prime] :
    sourceFrobenius p ≫ (canonicalBase p).sourceToClosed =
      (canonicalBase p).sourceToClosed ≫
        (DividedPowerScheme.Hom.id (canonicalBase p).dividedPowerScheme).zeroFiberMap := by
  apply (cancel_mono (canonicalBase p).dividedPowerScheme.ideal.subschemeι).mp
  rw [Category.assoc, Category.assoc, DividedPowerScheme.Hom.zeroFiberMap_comm]
  change sourceFrobenius p ≫
      (sourceToClosed p ≫ (DividedPowers.affineIdeal (I := padicIdeal p)).subschemeι) =
    sourceToClosed p ≫
      ((DividedPowers.affineIdeal (I := padicIdeal p)).subschemeι ≫ 𝟙 (baseScheme p))
  rw [sourceToClosed_comp, Category.comp_id, sourceToClosed_comp]
  rw [sourceFrobenius, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  let f : coordinateRing p →+* coordinateRing p :=
    Ideal.quotientMap (coordinateIdeal p) (frobenius (MvPolynomial Coord (ZMod p)) p)
      (fun a ha ↦ (coordinateIdeal p).pow_mem_of_mem ha p (Fact.out : p.Prime).pos)
  change f (algebraMap ℤ_[p] (coordinateRing p) a) =
    algebraMap ℤ_[p] (coordinateRing p) a
  simp only [IsScalarTower.algebraMap_apply ℤ_[p] (ZMod p) (coordinateRing p)]
  exact DFunLike.congr_fun
    (Subsingleton.elim (f.comp (algebraMap (ZMod p) (coordinateRing p)))
      (algebraMap (ZMod p) (coordinateRing p))) (algebraMap ℤ_[p] (ZMod p) a)

/-- Degree-zero crystalline cohomology is the ring of global crystalline functions. -/
abbrev cohomology (p : ℕ) [Fact p.Prime] : RingCat.{1} :=
  RingedSite.Hom.globalSectionsRing (canonicalBase p).ringedSite

/-- Pullback of global crystalline functions by the actual geometric Frobenius. -/
def frobeniusOnCohomology (p : ℕ) [Fact p.Prime] : cohomology p ⟶ cohomology p :=
  (AlgebraicGeometry.Scheme.Crystalline.Ringed.morphism (canonicalBase p) (canonicalBase p)
    (DividedPowerScheme.Hom.id (canonicalBase p).dividedPowerScheme)
    (Category.id_comp _) (sourceFrobenius p) (sourceFrobenius_over p)).globalSectionsMap

/-- Evaluation of crystalline functions on a genuine completed-envelope stage, followed by
reduction to the requested principal-adic quotient. -/
def cohomologyStageEvaluation {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) (n : ℕ) :
    cohomology p →+* data.D ⧸ Ideal.span {(p : data.D)} ^ n :=
  let Z := data.completedObject
  let B := canonicalBase p
  let T := CechCrisCover.completedSmallStage (PadicInt.dividedPowers p)
    (coordinate_prime_bot p) (coordinate_p_nilpotent p) B.ideal B.dividedPowers B.compatible
    B.sourceToClosed (𝟙 (affineScheme p)) (sourceToClosed_comp p) rfl
    (canonicalBase_dividedPowersCompatible p)
    (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 (affineScheme p))) Z n
  let R := pAdicQuotientRing (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (coordinateRing p)) (coordinate_prime_bot p)
    (coordinate_p_nilpotent p) Z n
  let evaluation := (limit.π B.ringedSite.structureSheaf.obj (op T)).hom
  let functions := (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
    (ULift.ringEquiv : ULift.{1} Γ(Spec (CommRingCat.of R), ⊤) ≃+*
      Γ(Spec (CommRingCat.of R), ⊤)).toRingHom
  (Ideal.Quotient.factorPow (Ideal.span {(p : data.D)})
    (Nat.le_add_right n (pAdicOffset (PadicInt.dividedPowers p)
      (algebraMap ℤ_[p] (coordinateRing p)) (coordinate_prime_bot p)
      (coordinate_p_nilpotent p) Z))).comp (functions.comp evaluation)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at crystalline quotient stages commutes with principal-power reduction. -/
theorem cohomologyStageEvaluation_compatible {p : ℕ} [Fact p.Prime]
    (data : EnvelopeData p) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (Ideal.span {(p : data.D)}) hle).comp
        (cohomologyStageEvaluation data n) = cohomologyStageEvaluation data m := by
  let B := canonicalBase p
  let Z := data.completedObject
  let J : Ideal data.D := Ideal.span {(p : data.D)}
  let offset := pAdicOffset (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (coordinateRing p)) (coordinate_prime_bot p)
    (coordinate_p_nilpotent p) Z
  let T := CechCrisCover.completedSmallStage (PadicInt.dividedPowers p)
    (coordinate_prime_bot p) (coordinate_p_nilpotent p) B.ideal B.dividedPowers B.compatible
    B.sourceToClosed (𝟙 (affineScheme p)) (sourceToClosed_comp p) rfl
    (canonicalBase_dividedPowersCompatible p)
    (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 (affineScheme p))) Z
  let R := pAdicQuotientRing (PadicInt.dividedPowers p)
    (algebraMap ℤ_[p] (coordinateRing p)) (coordinate_prime_bot p)
    (coordinate_p_nilpotent p) Z
  let evaluation (k : ℕ) (s : cohomology p) : R k :=
    (Scheme.ΓSpecIso (CommRingCat.of (R k))).hom.hom
      ((limit.π B.ringedSite.structureSheaf.obj (op (T k))) s).down
  have hstep (k : ℕ) (s : cohomology p) :
      Ideal.Quotient.factorPow J (Nat.add_le_add_right k.le_succ offset)
        (evaluation (k + 1) s) = evaluation k s := by
    let step := CechCrisCover.completedSmallStep (PadicInt.dividedPowers p)
      (coordinate_prime_bot p) (coordinate_p_nilpotent p) B.ideal B.dividedPowers B.compatible
      B.sourceToClosed (𝟙 (affineScheme p)) (sourceToClosed_comp p) rfl
      (canonicalBase_dividedPowersCompatible p)
      (AlgebraicGeometry.IsOpenImmersion.of_isIso (𝟙 (affineScheme p))) Z k
    let q : R (k + 1) →+* R k :=
      Ideal.Quotient.factorPow J (Nat.add_le_add_right k.le_succ offset)
    have hw := congrArg (fun f ↦ (f s).down)
      (limit.w B.ringedSite.structureSheaf.obj step.op)
    have hw' : (Spec.map (CommRingCat.ofHom q)).appTop.hom
        ((limit.π B.ringedSite.structureSheaf.obj (op (T (k + 1)))) s).down =
        ((limit.π B.ringedSite.structureSheaf.obj (op (T k))) s).down := hw
    have hΓ := congrArg (fun f ↦ f
        ((limit.π B.ringedSite.structureSheaf.obj (op (T (k + 1)))) s).down)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom q))
    exact hΓ.symm.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of (R k))).hom hw')
  apply RingHom.ext
  intro s
  have hraw : evaluation m s =
      Ideal.Quotient.factorPow J (Nat.add_le_add_right hle offset) (evaluation n s) :=
    Ideal.Quotient.eq_factor_of_eq_factor_succ
      (fun i j hij ↦ Ideal.pow_le_pow_right (Nat.add_le_add_right hij offset))
      (fun k ↦ evaluation k s) (fun k ↦ (hstep k s).symm) hle
  change Ideal.Quotient.factorPow J hle
      (Ideal.Quotient.factorPow J (Nat.le_add_right n offset) (evaluation n s)) =
    Ideal.Quotient.factorPow J (Nat.le_add_right m offset) (evaluation m s)
  rw [hraw]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (evaluation n s)
  rw [← ha]
  rfl

/-- The comparison to the completed envelope is the limit of the actual stage evaluations. -/
def cohomologyToCompleted {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    cohomology p →+* data.D :=
  (@AdicCompletion.ofAlgEquiv data.D _ (Ideal.span {(p : data.D)})
    data.completedObject.complete).symm.toRingHom.comp
    (AdicCompletion.liftRingHom (Ideal.span {(p : data.D)})
      (cohomologyStageEvaluation data) (cohomologyStageEvaluation_compatible data))

/-- Global crystalline functions have zero completed relative differential. -/
theorem cohomologyToCompleted_closed {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (s : cohomology p) : cohomologyToCompleted data s ∈ closedForms data := sorry

/-- The additive comparison from crystalline functions to closed completed-envelope elements. -/
def cohomologyToClosedForms {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    cohomology p →+ closedForms data :=
  (cohomologyToCompleted data).toAddMonoidHom.codRestrict
    (closedForms data) (cohomologyToCompleted_closed data)

/-- Evaluation identifies crystalline global functions bijectively with closed elements. -/
theorem cohomologyToClosedForms_bijective {p : ℕ} [Fact p.Prime] (data : EnvelopeData p) :
    Function.Bijective (cohomologyToClosedForms data) := sorry

/-- The comparison intertwines geometric Frobenius pullback and completed polynomial Frobenius. -/
theorem cohomologyToClosedForms_frobenius {p : ℕ} [Fact p.Prime] (data : EnvelopeData p)
    (s : cohomology p) :
    cohomologyToClosedForms data (frobeniusOnCohomology p s) =
      frobeniusOnClosedForms data (cohomologyToClosedForms data s) := sorry

/-- Crystalline global functions on the squared origin contain nonzero `p`-torsion. -/
theorem cohomology_has_p_torsion (p : ℕ) [Fact p.Prime] :
    ∃ t : cohomology p, t ≠ 0 ∧ (p : ℤ) • t = 0 := sorry

/-- Geometric Frobenius pullback on crystalline global functions of the squared origin
is not injective. -/
theorem frobeniusPullback_not_injective (p : ℕ) [Fact p.Prime] :
    ¬ Function.Injective (frobeniusOnCohomology p) := sorry

end Crystalline.SquaredOrigin
