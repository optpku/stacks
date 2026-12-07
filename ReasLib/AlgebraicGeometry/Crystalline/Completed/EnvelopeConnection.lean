module

public import ReasLib.AlgebraicGeometry.Crystalline.Completed.StageConnection
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.CoefficientMap
public import ReasLib.RingTheory.AdicCompletion.CompleteTarget
public import ReasLib.RingTheory.DividedPowers.Envelope.Crystalline
public import ReasLib.RingTheory.DividedPowers.Envelope.Coproduct
public import ReasLib.RingTheory.DividedPowers.Envelope.Coordinates
public import ReasLib.RingTheory.DividedPowers.Envelope.TensorPowerCompletion
public import ReasLib.RingTheory.DividedPowers.Polynomial.Completion
public import ReasLib.RingTheory.DividedPowers.Polynomial.Coefficients
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.AdicCompletion.Comparison
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic.QuasiNilpotent

@[expose] public section

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open KaehlerDifferential.DeRham DividedPowers.PAdic DPPolynomial.DeRham
open scoped TensorProduct

universe u

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope

/-- Extend the projections to the completion to split its canonical map;
complete modules are closed under this explicit linear retract. -/
private theorem coefficientLimit_isAdicComplete {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG)
    (S : ℕᵒᵖ ⥤ ModuleCat.{u} R) (hS : ∀ j, IsAdicComplete I (S.obj j)) :
    IsAdicComplete I (limit S : ModuleCat.{u} R) := by
  letI (j : ℕᵒᵖ) : IsAdicComplete I (S.obj j) := hS j
  let M := (limit S : ModuleCat.{u} R)
  let f (j : ℕᵒᵖ) : AdicCompletion I M →ₗ[R] S.obj j :=
    ((AdicCompletion.ofLinearEquiv I (S.obj j)).symm : _ →ₗ[R] _).comp
      ((AdicCompletion.map I (limit.π S j).hom).restrictScalars R)
  have hf (j : ℕᵒᵖ) (x : AdicCompletion I M) :
      AdicCompletion.of I (S.obj j) (f j x) =
        AdicCompletion.map I (limit.π S j).hom x := by
    exact (AdicCompletion.ofLinearEquiv I (S.obj j)).apply_symm_apply _
  have hnat (i j : ℕᵒᵖ) (a : i ⟶ j) : (S.map a).hom.comp (f i) = f j := by
    apply LinearMap.ext
    intro x
    apply (AdicCompletion.ofLinearEquiv I (S.obj j)).injective
    change AdicCompletion.of I (S.obj j) ((S.map a) (f i x)) =
      AdicCompletion.of I (S.obj j) (f j x)
    rw [← AdicCompletion.map_of, hf, hf, AdicCompletion.map_comp_apply]
    exact congrArg (fun g ↦ AdicCompletion.map I g x)
      (congrArg ModuleCat.Hom.hom (limit.w S a))
  let c : Cone S :=
    { pt := ModuleCat.of R (AdicCompletion I M)
      π :=
        { app j := ModuleCat.ofHom (f j)
          naturality i j a := by
            ext x
            exact (LinearMap.congr_fun (hnat i j a) x).symm } }
  let g := (limit.lift S c).hom
  have hg (x : M) : g (AdicCompletion.of I M x) = x := by
    apply Concrete.limit_ext S _ _
    intro j
    change (limit.lift S c ≫ limit.π S j) (AdicCompletion.of I M x) = _
    rw [limit.lift_π]
    change (AdicCompletion.ofLinearEquiv I (S.obj j)).symm
      (AdicCompletion.map I (limit.π S j).hom (AdicCompletion.of I M x)) = _
    rw [AdicCompletion.map_of]
    exact (AdicCompletion.ofLinearEquiv I (S.obj j)).symm_apply_apply _
  have hmap {V W : Type u} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
      (f : V →ₗ[R] W) (n : ℕ) {x y : V}
      (h : x ≡ y [SMOD (I ^ n • (⊤ : Submodule R V))]) :
      f x ≡ f y [SMOD (I ^ n • (⊤ : Submodule R W))] := by
    apply (h.map f).mono
    rw [Submodule.map_smul'']
    exact Submodule.smul_le.mpr fun _ hr _ _ ↦
      Submodule.smul_mem_smul hr Submodule.mem_top
  letI : IsAdicComplete I (AdicCompletion I M) := AdicCompletion.isAdicComplete hI
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    have hzero : AdicCompletion.of I M x = 0 :=
      IsHausdorff.haus inferInstance _ (fun n ↦ by simpa using hmap (AdicCompletion.of I M) n (hx n))
    have := congrArg g hzero
    simpa only [hg, map_zero] using this
  · intro seq hseq
    obtain ⟨x, hx⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I (AdicCompletion I M))
      (f := fun n ↦ AdicCompletion.of I M (seq n))
      (fun {m n} h ↦ hmap (AdicCompletion.of I M) m (hseq h))
    exact ⟨g x, fun n ↦ by simpa only [hg] using hmap g n (hx n)⟩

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

/-- The least exponent killing `p` in the specified fibre. It is determined by
`hpnil`, without selecting data from an unproved envelope existence theorem. -/
private def bound : ℕ := by
  classical
  exact Nat.find hpnil

include hJ in
/-- The fibre's nilpotence exponent also bounds the envelope ideal: its power
lies in the presentation kernel, whose image lies in the envelope PD ideal. -/
private theorem bound_le :
    Ideal.span {(p : E.D)} ^ bound p hpnil ≤ E.D.ideal := by
  classical
  rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
  have hp : (p : P) ^ bound p hpnil ∈ J := by
    rw [hJ, RingHom.mem_ker]
    simpa only [bound, map_pow, map_natCast] using (Nat.find_spec hpnil)
  have hmem := E.ideal_map (Ideal.mem_map_of_mem E.toD hp)
  simpa only [SetLike.mem_coe, bound, map_pow, map_natCast] using hmem

include hπ hJ hIC hpnil hE in
/-- The prime is nilpotent in the distinguished quotient of the envelope.
The original public hypotheses are retained for compatibility with its consumers. -/
theorem quotientNilpotent : IsNilpotent (p : E.D ⧸ E.D.ideal) :=
  ⟨bound p hpnil,
    (map_pow (Ideal.Quotient.mk E.D.ideal) (p : E.D) _).symm.trans
      ((Ideal.Quotient.eq_zero_iff_mem).mpr
        (bound_le p γ π hJ hpnil E
          (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton (p : E.D))) _)))⟩

/-- The completed universal envelope with its extended divided powers and quotient to the fibre. -/
@[implicit_reducible] def envelopeObject :=
  let N := bound p hpnil
  let hN := bound_le p γ π hJ hpnil E
  envelopeCompletedCrisObject p γ (algebraMap A C) π.toRingHom hπ π.comp_algebraMap
    hIC hpnil hJ E hE N hN (envelopeCompletionDividedPowers E N hN)
    (envelopeCompletionDividedPowers_isDPMorphism E N hN)

/-- The completed crystalline base map is the completion of the presentation's structural map. -/
theorem baseMap_eq :
    (envelopeObject p γ π hπ hJ hIC hpnil E hE).base.toRingHom =
      (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)).comp
        (E.toD.comp (algebraMap A P)) :=
  congrArg (fun f : A →+* E.D ↦
    (algebraMap E.D (AdicCompletion (Ideal.span {(p : E.D)}) E.D)).comp f) E.base_toD

variable {γ}

/-- The completed coefficient ring of the universal envelope. -/
abbrev ring := AdicCompletion (Ideal.span {(p : E.D)}) E.D

variable (γ)

/-- The compatible extension transported to the image of the original divided-power ideal. -/
private def imageExtension :
    {δhat : DividedPowers (Ideal.map (algebraMap E.D (ring p E)) E.D.ideal) //
      E.D.dividedPowers.IsDPMorphism δhat (algebraMap E.D (ring p E))} :=
  let h := AdicCompletion.map_eq_ker_toQuotient (Ideal.span {(p : E.D)}) E.D.ideal
    (Submodule.fg_span_singleton (p : E.D))
    (bound p hpnil) (bound_le p γ π hJ hpnil E)
  h.symm ▸ ⟨(envelopeObject p γ π hπ hJ hIC hpnil E hE).B.dividedPowers,
    envelopeCompletionDividedPowers_isDPMorphism E _ _⟩

/-- The canonical extended divided powers on the image ideal in the completed envelope. -/
def completionPowers := (imageExtension p γ π hπ hJ hIC hpnil E hE).val

/-- The canonical image-ideal divided powers extend the original envelope divided powers. -/
theorem completionPowers_extends :
    E.D.dividedPowers.IsDPMorphism (completionPowers p γ π hπ hJ hIC hpnil E hE)
      (algebraMap E.D (ring p E)) :=
  (imageExtension p γ π hπ hJ hIC hpnil E hE).property

variable {γ}

/-- Connections relative to the base map of the specified envelope. -/
abbrev connectionType (M : ModuleCat.{u} (ring p E)) :=
  -- Local instance justification (noncanonical choice): the explicit envelope selects the structural map defining relative differentials.
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  Connection.Adic A E.D E.D.dividedPowers p M

variable (γ)

/-- Completed forms on the original envelope identify with those on its completion. -/
private def originalFormsEquiv :=
  DividedPowerDifferential.completedFormsEquivOfExtension
    (E.toD.comp (algebraMap A P)) E.D.dividedPowers p
    (quotientNilpotent p γ π hπ hJ hIC hpnil E hE)
    (bound p hpnil) (bound_le p γ π hJ hpnil E)
    (envelopeObject p γ π hπ hJ hIC hpnil E hE).B.dividedPowers
    (envelopeCompletionDividedPowers_isDPMorphism E _ _)

/-- The completed differential module on the actual completed crystalline envelope. -/
def completedForms : ModuleCat.{u} (ring p E) :=
  ModuleCat.of (envelopeObject p γ π hπ hJ hIC hpnil E hE).B
    (CrystallineStagePDConnection.completedOneForms γ hIC hpnil (envelopeObject p γ π hπ hJ hIC hpnil E hE))

/-- Completed original-envelope forms identify with the actual completed crystalline envelope forms. -/
def formsEquiv :
    DividedPowerDifferential.originalCompletion
      (E.toD.comp (algebraMap A P)) E.D.dividedPowers p ≃ₗ[ring p E] completedForms p γ π hπ hJ hIC hpnil E hE :=
  let h := congrArg (fun f : A →+* E.D ↦ (algebraMap E.D (ring p E)).comp f) E.base_toD
  let forms (f : A →+* ring p E) : ModuleCat.{u} (ring p E) :=
    ModuleCat.of (ring p E) (AdicCompletion (Ideal.span {(p : ring p E)})
      (dividedPowerDifferential f (envelopeObject p γ π hπ hJ hIC hpnil E hE).B.dividedPowers))
  (originalFormsEquiv p γ π hπ hJ hIC hpnil E hE).trans (eqToIso (congrArg forms h.symm)).toLinearEquiv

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

/-- The genuine geometric quotient stages of a completed universal envelope. -/
abbrev stages :=
  CechCrisCover.completedSmallSystem γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE)

/-- The inverse system of actual crystalline coefficients, with envelope scalars. -/
abbrev coefficientSystem :=
  CrystallineStagePDConnection.envelopeSystem γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F

/-- The inverse limit of the actual crystalline coefficient modules. -/
def coefficientModule : ModuleCat.{u} (ring p E) :=
  CrystallineStagePDConnection.completedModule γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F

/-- The coefficient projection to the actual shifted quotient stage. -/
abbrev coefficientProjection (e : ℕ) :=
  CrystallineStagePDConnection.coefficientProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e

variable [IsCrystal F] [IsLocallyQuasiCoherent F]

/-- The inverse limit of crystalline coefficients is complete for the principal-adic topology. -/
theorem coefficientModule_isAdicComplete :
    IsAdicComplete (Ideal.span {(p : ring p E)}) (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) := by
  let Z := envelopeObject p γ π hπ hJ hIC hpnil E hE
  let S := coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
  change IsAdicComplete (Ideal.span {(p : ring p E)}) (limit S : ModuleCat.{u} (ring p E))
  apply coefficientLimit_isAdicComplete _ (Submodule.fg_span_singleton _) S
  intro e
  change IsAdicComplete (Ideal.span {(p : ring p E)})
    (CrystallineStagePDConnection.envelopeModule γ hIC hpnil IS γS hc x₀ eX.hom
      heX hI hγ inferInstance Z F e.unop)
  letI : Module (CrystallineStagePDConnection.ring γ hIC hpnil Z e.unop)
      (CrystallineStagePDConnection.envelopeModule γ hIC hpnil IS γS hc x₀ eX.hom
        heX hI hγ inferInstance Z F e.unop) :=
    (CrystallineStagePDConnection.coefficientModule γ hIC hpnil IS γS hc x₀ eX.hom
      heX hI hγ inferInstance Z F e.unop).isModule
  let k := e.unop + pAdicOffset γ (algebraMap A C) hIC hpnil Z
  have hzero : (p : CrystallineStagePDConnection.ring γ hIC hpnil Z e.unop) ^ k = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(p : ring p E)} ^ k) ((p : ring p E) ^ k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)
  apply IsAdicComplete.of_pow_smul_top_eq_bot _ k
  apply le_antisymm ?_ bot_le
  intro x hx
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, rfl⟩ := hx
  rw [Submodule.mem_bot]
  change (pAdicQuotientMk γ (algebraMap A C) hIC hpnil Z e.unop).toRingHom
    ((p : ring p E) ^ k) • y = 0
  rw [map_pow, map_natCast, hzero, zero_smul]

/-- Complete coefficients identify with completed degree-zero tensors through the canonical tensor unit. -/
private def degreeZeroEquiv :
    coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ≃+
      CrystallineStagePDConnection.completedTensorTerm γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F 0 :=
  -- Local instance justification (proof-local temporary data): completeness of this actual crystalline coefficient limit is the named completion law.
  letI := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
  -- Local instance justification (instance diamond): completion of the tensor unit uses the tensor action fixed by the stage complex.
  letI : Module (ring p E)
      (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ⊗[ring p E] ring p E) := TensorProduct.instModule
  (AdicCompletion.ofLinearEquiv (Ideal.span {(p : ring p E)})
    (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)).toAddEquiv.trans
      (AdicCompletion.congr (Ideal.span {(p : ring p E)})
        (TensorProduct.rid (ring p E) (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)).symm).toAddEquiv

/-- The canonical degree-zero map uses completeness and the tensor right unit. -/
private def degreeZero := (degreeZeroEquiv p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).toAddMonoidHom

/-- Completed degree-one tensors are compared using the canonical differential completion equivalence. -/
private def degreeOne :
    CrystallineStagePDConnection.completedTensorTerm γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F 1 →+
      completedTensorB (ring p E) p (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
        (DividedPowerDifferential.originalCompletion
          (E.toD.comp (algebraMap A P)) E.D.dividedPowers p) :=
  (AdicCompletion.map (M := coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ⊗[ring p E] completedForms p γ π hπ hJ hIC hpnil E hE) (Ideal.span {(p : ring p E)})
    (TensorProduct.map (LinearMap.id : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₗ[ring p E] _)
      (formsEquiv p γ π hπ hJ hIC hpnil E hE).symm.toLinearMap)).toAddMonoidHom

/-- The completed additive connection is transported from the actual inverse-limit differential. -/
private def connectionAddMap :=
  (degreeOne p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).comp
    ((CrystallineStagePDConnection.completedDifferential γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F 0).comp
      (degreeZero p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F))

/-- The canonical completed differential satisfies the scalar Leibniz identity. -/
theorem connection_leibniz (r : ring p E) (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    connectionAddMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (r • m) =
      r • connectionAddMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F m +
        AdicCompletion.of (Ideal.span {(p : ring p E)}) _
          (m ⊗ₜ[ring p E] AdicCompletion.completeAddMap E.D E.D p
            (dividedPowerDifferentialDerivation
              (E.toD.comp (algebraMap A P)) E.D.dividedPowers).toAddMonoidHom r) := sorry

/-- The connection on crystalline coefficients is induced by the actual quotient-stage differentials. -/
def connection : connectionType p E (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :=
  -- Local instance justification (noncanonical choice): the connection structure is relative to the explicit envelope's structural map.
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  { toAddMonoidHom := connectionAddMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    leibniz := connection_leibniz p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F }

/-- The canonical crystalline connection has zero intrinsic curvature. -/
theorem connection_isIntegrable :
    -- Local instance justification (noncanonical choice): intrinsic curvature is relative to this envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    Connection.Adic.IsIntegrable A E.D E.D.dividedPowers p (connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) := sorry

/-- Projection of a completed original-envelope coefficient tensor to the actual crystalline one-form stage. -/
def tensorProjection (e : ℕ) :
    completedTensorB (ring p E) p (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)
      (DividedPowerDifferential.originalCompletion
        (E.toD.comp (algebraMap A P)) E.D.dividedPowers p) →+
      (CrystallineStagePDConnection.deRhamComplex γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e).X 1 :=
  (CrystallineStagePDConnection.completedTensorProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 1).comp
    (AdicCompletion.map (M := coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ⊗[ring p E] DividedPowerDifferential.originalCompletion (E.toD.comp (algebraMap A P)) E.D.dividedPowers p) (Ideal.span {(p : ring p E)})
      (TensorProduct.map
        (LinearMap.id : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₗ[ring p E] _)
        (formsEquiv p γ π hπ hJ hIC hpnil E hE).toLinearMap)).toAddMonoidHom

/-- The form transport and its inverse cancel before projecting to a stage. -/
private theorem tensorProjection_degreeOne (e : ℕ)
    (t : CrystallineStagePDConnection.completedTensorTerm γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F 1) :
    tensorProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e (degreeOne p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F t) =
      CrystallineStagePDConnection.completedTensorProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 1 t := by
  let f := TensorProduct.map
    (LinearMap.id : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₗ[ring p E] _)
    (formsEquiv p γ π hπ hJ hIC hpnil E hE).toLinearMap
  let g := TensorProduct.map
    (LinearMap.id : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₗ[ring p E] _)
    (formsEquiv p γ π hπ hJ hIC hpnil E hE).symm.toLinearMap
  have hcancel : f.comp g = LinearMap.id := by
    dsimp only [f, g]
    rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearEquiv.comp_symm,
      TensorProduct.map_id]
  change CrystallineStagePDConnection.completedTensorProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 1
    (AdicCompletion.map (Ideal.span {(p : ring p E)}) f
      (AdicCompletion.map (Ideal.span {(p : ring p E)}) g t)) = _
  rw [AdicCompletion.map_comp_apply, hcancel, AdicCompletion.map_id, LinearMap.id_apply]

/-- The completed tensor unit projects to the genuine coefficient projection. -/
private theorem degreeZero_projection (e : ℕ)
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    CrystallineStagePDConnection.completedTensorProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 0
      (degreeZero p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F m) = coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e m := by
  -- Local instance justification (defeq pin): degree-zero forms are the envelope ring,
  -- with its canonical self-action, also when the scalar type is spelled `ring p E`.
  letI : Module (ring p E)
      (exteriorPower.form (envelopeObject p γ π hπ hJ hIC hpnil E hE).B
        (CrystallineStagePDConnection.completedOneForms γ hIC hpnil
          (envelopeObject p γ π hπ hJ hIC hpnil E hE)) 0) :=
    inferInstanceAs (Module (ring p E) (ring p E))
  change CrystallineStagePDConnection.completedTensorProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 0
    (AdicCompletion.of _ _ (m ⊗ₜ[ring p E] (1 : ring p E))) = _
  change CrystallineStagePDConnection.tensorQuotientProjection γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e 0
    (Submodule.Quotient.mk (m ⊗ₜ[ring p E] (1 : ring p E))) = _
  rw [CrystallineStagePDConnection.tensorQuotientProjection_mk]
  change (pAdicQuotientMk γ (algebraMap A C) hIC hpnil
      (envelopeObject p γ π hπ hJ hIC hpnil E hE) e).toRingHom (1 : ring p E) •
    (CrystallineStagePDConnection.semilinearCoefficientProjection γ hIC hpnil IS γS hc
      x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e m) = _
  rw [map_one, one_smul]
  rfl

/-- At each actual quotient stage the completed connection recovers the crystalline differential. -/
theorem connection_π (e : ℕ) (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    tensorProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e ((connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).toAddMonoidHom m) =
      (CrystallineStagePDConnection.deRhamComplex γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F e).d 0 1
        (coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e m) := by
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  change tensorProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e
    (degreeOne p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
      (CrystallineStagePDConnection.completedDifferential γ hIC hpnil IS γS hc x₀ eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) F 0
        (degreeZero p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F m))) = _
  rw [tensorProjection_degreeOne, CrystallineStagePDConnection.completedDifferential_stage,
    degreeZero_projection]

variable {G : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀}

/-- A crystalline coefficient morphism acts on each actual stage through its section map. -/
def coefficientStageMap (φ : F ⟶ G) (e : ℕ) :
    (coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).obj (op e) ⟶ (coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G).obj (op e) :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of (CrystallineStagePDConnection.ring γ hIC hpnil
      (envelopeObject p γ π hπ hJ hIC hpnil E hE) e))).inv.hom.comp
        (pAdicQuotientMk γ (algebraMap A C) hIC hpnil
          (envelopeObject p γ π hπ hJ hIC hpnil E hE) e).toRingHom)).map
    ((φ.app ((stages p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ).obj e)).val.app (op ⊤))

/-- Stagewise section maps commute with the genuine crystalline coefficient restrictions. -/
theorem coefficientSystemMap_naturality (φ : F ⟶ G) {i j : ℕᵒᵖ} (a : i ⟶ j) :
    (coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).map a ≫ coefficientStageMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ j.unop =
      coefficientStageMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ i.unop ≫ (coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G).map a := by
  let τ : coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ⟶
      coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G :=
    NatTrans.ofOpSequence
      (fun e ↦ coefficientStageMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ e)
      (by
        intro e
        change (Functor.ofOpSequence _).map (homOfLE (Nat.le_add_right e 1)).op ≫ _ =
          _ ≫ (Functor.ofOpSequence _).map (homOfLE (Nat.le_add_right e 1)).op
        rw [Functor.ofOpSequence_map_homOfLE_succ,
          Functor.ofOpSequence_map_homOfLE_succ]
        ext m
        let f := CechCrisCover.completedSmallStep γ hIC hpnil IS γS hc x₀
          eX.hom heX hI hγ inferInstance (envelopeObject p γ π hπ hJ hIC hpnil E hE) e
        have hn := (Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening).homEquiv_naturality_left_square
          (φ.app _) (G.comparison f) (F.comparison f) (φ.app _) (φ.natural f)
        have hs := congrArg (fun h ↦ Scheme.Modules.Hom.app h ⊤) hn
        exact ConcreteCategory.congr_hom hs.symm m)
  exact τ.naturality a

/-- The natural transformation of coefficient systems uses the actual stage section maps. -/
def coefficientSystemMap (φ : F ⟶ G) :
    coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F ⟶ coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G where
  app e := coefficientStageMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ e.unop
  naturality := fun _ _ a ↦ coefficientSystemMap_naturality p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ a

/-- The inverse-limit coefficient map induced by a crystalline module morphism. -/
def coefficientMap (φ : F ⟶ G) :
    coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₗ[ring p E] coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G :=
  (lim.map (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)).hom

/-- The inverse-limit coefficient map respects completed-envelope scalars. -/
theorem coefficientMap_smul (φ : F ⟶ G) (r : ring p E) (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ (r • m) = r • coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ m :=
  (coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ).map_smul r m

variable [IsCrystal G] [IsLocallyQuasiCoherent G]

/-- The induced coefficient map is horizontal for the canonical completed connections. -/
theorem connection_map_commutes (φ : F ⟶ G) (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    (connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G).toAddMonoidHom (coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ m) =
      Connection.Adic.tensorMap (δ := E.D.dividedPowers) (coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)
        ((connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F).toAddMonoidHom m) := sorry

/-- A crystalline module morphism induces its actual horizontal coefficient map. -/
def connectionMap (φ : F ⟶ G) :
    -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    Connection.Adic.Hom (connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) (connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G) :=
  -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  Connection.Adic.Hom.of (coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)
    (connection_map_commutes p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)

/-- The horizontal coefficient construction preserves identity morphisms. -/
theorem connectionMap_id :
    -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    connectionMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (𝟙 F) = Connection.Adic.Hom.id (connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) := by
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  apply Connection.Adic.Hom.ext
  change (lim.map (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (𝟙 F))).hom = LinearMap.id
  have hmap : coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (𝟙 F) =
      𝟙 (coefficientSystem p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) := by
    ext e m
    rfl
  rw [hmap, lim.map_id]
  rfl

/-- The horizontal coefficient construction preserves composition. -/
theorem connectionMap_comp
    {H : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀}
    [IsCrystal H] [IsLocallyQuasiCoherent H] (φ : F ⟶ G) (ψ : G ⟶ H) :
    -- Local instance justification (noncanonical choice): connection operations are relative to this explicit envelope's structural map.
    letI := (E.toD.comp (algebraMap A P)).toAlgebra
    connectionMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (φ ≫ ψ) =
      Connection.Adic.Hom.comp (connectionMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ) (connectionMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G ψ) := by
  letI := (E.toD.comp (algebraMap A P)).toAlgebra
  apply Connection.Adic.Hom.ext
  change (lim.map (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (φ ≫ ψ))).hom =
    (lim.map (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G ψ)).hom.comp
      (lim.map (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ)).hom
  have hmap : coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F (φ ≫ ψ) =
      coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ ≫
        coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G ψ := by
    ext e m
    rfl
  rw [hmap, Functor.map_comp]
  rfl

/-- Each inverse-limit coefficient map projects to the given morphism on actual stage sections. -/
theorem coefficientMap_π (φ : F ⟶ G) (e : ℕ) (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ G e (coefficientMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ m) =
      coefficientStageMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ e (coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F e m) := by
  exact ConcreteCategory.congr_hom
    (limMap_π (coefficientSystemMap p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F φ) (op e)) m

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope.TensorCoordinates

open DividedPowerEnvelope.TensorPower

variable (p : ℕ) [Fact p.Prime]
variable {A C ι : Type u} [CommRing A] [CommRing C] [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (π : MvPolynomial ι A →ₐ[A] C) (hπ : Function.Surjective π)
variable {J : Ideal (MvPolynomial ι A)} (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = ⊥) (hpnil : IsNilpotent (p : C))
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)
variable (n : ℕ) {Jn : Ideal (MvPolynomial.TensorPower.carrier A ι n)}
variable (hJn : Jn = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom)
variable {hIJn : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) I ≤ Jn}
variable (En : DividedPowerEnvelope I γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) Jn hIJn)
variable (hEn : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι n)) hIJn En)

/-- The specified tensor-envelope comparison. Its inverse is the inverse of
this canonical map, not an additional isomorphism supplied by a caller. -/
abbrev coordinateComparison :=
  polynomialCompletionIso p I γ π hπ J hJ hIC hpnil hIJ E hE n Jn hJn hIJn En hEn

/-- The inverse of the specified canonical tensor-envelope comparison,
viewed as a ring map for restriction of coefficient scalars. -/
def coordinateInverse : targetAlgebra p E n →+* ring p En :=
  (coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).inv.hom.toRingHom

set_option maxHeartbeats 1000000 in
/-- A PD coordinate variable acts through the actual completed difference
between the zeroth and the corresponding positive tensor slot. -/
theorem coordinateInverse_variable (i : ι) (j : Fin n) :
    coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn
      (AdicCompletion.of (Ideal.span {(p : DPPolynomial (ring p E) (ι × Fin n))})
        (DPPolynomial (ring p E) (ι × Fin n)) (DPPolynomial.X (ring p E) (i, j))) =
      AdicCompletion.of (Ideal.span {(p : En.D)}) En.D
        (En.toD (MvPolynomial.TensorPower.difference A ι i j)) := by
  change (coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).inv.hom _ = _
  rw [← polynomialCompletionIso_difference p E π hJ n hJn En hEn hE i j]
  exact ConcreteCategory.congr_hom
    (coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).hom_inv_id _

/-- The actual completed tensor envelope, for all tensor degrees (in particular
`n = 1, 2`). Surjectivity comes from the zeroth polynomial slot. -/
abbrev object :=
  envelopeObject p γ (MvPolynomial.TensorPower.diagonal A ι π n)
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn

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

/-- The actual completed crystalline coprojection for a specified tensor slot.
Both completions use the fibre's nilpotence bound, just as `envelopeObject`. -/
def slotMorphism (j : Fin (n + 1)) :
    envelopeObject p γ π hπ hJ hIC hpnil E hE ⟶
      object p γ π hπ hIC hpnil n hJn En hEn :=
  DividedPowerEnvelope.TensorPower.coprojection p I γ π hπ J hJ hIC hpnil hIJ E hE
    (bound p hpnil) (bound_le p γ π hJ hpnil E)
    (envelopeCompletionDividedPowers E _ _)
    (envelopeCompletionDividedPowers_isDPMorphism E _ _)
    Jn hJn hIJn En hEn (bound p hpnil)
    (bound_le p γ (MvPolynomial.TensorPower.diagonal A ι π n) hJn hpnil En)
    (envelopeCompletionDividedPowers En _ _)
    (envelopeCompletionDividedPowers_isDPMorphism En _ _) j

/-- The scalar map of the actual completed crystalline tensor slot. -/
def slotRingMap (j : Fin (n + 1)) : ring p E →+* ring p En :=
  (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).map.toRingHom

/-- The geometric zeroth slot is the completed base-envelope map used by
the polynomial coordinate comparison. -/
theorem slotRingMap_zero :
    slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0 =
      AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE) := by
  let Xn := object p γ π hπ hIC hpnil n hJn En hEn
  let f : E.D ⟶ Xn.B := DividedPowers.DPMorphism.comp
    (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0).map
    (DividedPowers.DPMorphism.mk' (envelopeCompletionDividedPowers_isDPMorphism E _ _))
  let g : E.D ⟶ Xn.B := DividedPowers.DPMorphism.comp
    (DividedPowers.DPMorphism.mk' (envelopeCompletionDividedPowers_isDPMorphism En _ _))
    (baseToTensorDP E π hJ n hJn En hE)
  have hpoly : f.toRingHom.comp E.toD = g.toRingHom.comp E.toD := by
    apply RingHom.ext
    intro t
    change slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0
      (algebraMap E.D (ring p E) (E.toD t)) =
        algebraMap En.D (ring p En) (baseToTensor E π hJ n hJn En hE (E.toD t))
    have hs := coprojection_slot p I γ π hπ J hJ hIC hpnil hIJ E hE
      (bound p hpnil) (bound_le p γ π hJ hpnil E)
      (envelopeCompletionDividedPowers E _ _)
      (envelopeCompletionDividedPowers_isDPMorphism E _ _)
      Jn hJn hIJn En hEn (bound p hpnil)
      (bound_le p γ (MvPolynomial.TensorPower.diagonal A ι π n) hJn hpnil En)
      (envelopeCompletionDividedPowers En _ _)
      (envelopeCompletionDividedPowers_isDPMorphism En _ _) 0 t
    exact hs.trans (congrArg (algebraMap En.D (ring p En))
      (RingHom.congr_fun (baseToTensor_spec E π hJ n hJn En hE) t)).symm
  have hbase : DividedPowers.IsDPMorphism γ Xn.B.dividedPowers
      ((g.toRingHom.comp E.toD).comp (algebraMap A (MvPolynomial ι A))) := by
    rw [RingHom.comp_assoc, ← E.base_toD]
    exact g.isDPMorphism.comp _ E.base.isDPMorphism
  have hideal : Ideal.map (g.toRingHom.comp E.toD) J ≤ Xn.B.ideal := by
    rw [← Ideal.map_map]
    exact (Ideal.map_mono E.ideal_map).trans
      ((DividedPowers.isDPMorphism_iff _ _ _).mp g.isDPMorphism).1
  obtain ⟨u, _, hu⟩ := hE (g.toRingHom.comp E.toD) hbase hideal
  have hfg : f = g := (hu f hpoly).trans (hu g rfl).symm
  have hdense :
      (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0).comp
          (algebraMap E.D (ring p E)) =
        (AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE)).comp
          (algebraMap E.D (ring p E)) := by
    apply RingHom.ext
    intro x
    change slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0
      (AdicCompletion.of (Ideal.span {(p : E.D)}) E.D x) =
        AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE)
          (AdicCompletion.of (Ideal.span {(p : E.D)}) E.D x)
    rw [AdicCompletion.Nat.map_of]
    exact congrArg (fun h : E.D ⟶ Xn.B ↦ h.toRingHom x) hfg
  apply RingHom.ext
  intro x
  apply AdicCompletion.ext_evalₐ
  intro k
  let q := (AdicCompletion.evalₐ (Ideal.span {(p : En.D)}) k).toRingHom
  have hnil : IsNilpotent (p : En.D ⧸ Ideal.span {(p : En.D)} ^ k) := by
    refine ⟨k, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {(p : En.D)} ^ k) ((p : En.D) ^ k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)
  have hq := DividedPowers.PAdic.CompletionMap.hom_ext p hnil
    (q.comp (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0))
    (q.comp (AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE)))
    (by simpa only [RingHom.comp_assoc] using congrArg (fun h ↦ q.comp h) hdense)
  exact RingHom.congr_fun hq x

/-- Actual crystalline coefficients on the tensor envelope. This is the inverse
limit of the quotient-stage values of `F`, before changing coordinates. -/
abbrev envelopeCoefficients :=
  coefficientModule p γ (MvPolynomial.TensorPower.diagonal A ι π n)
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
    IS γS hc x₀ eX heX hI hγ F

/-- Restrict an actual completed crystalline coefficient along a tensor slot.
The map is the inverse limit of geometric restrictions, with their actual
stage reindexing; it is not a chosen identification of coefficient modules. -/
def slotRestriction (j : Fin (n + 1)) :
    coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F →ₛₗ[
      slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j]
      envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F :=
  CrystallineCrossStage.coefficientMap γ hIC hpnil hIC hpnil IS γS hc x₀
    eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
    (envelopeObject p γ π hπ hJ hIC hpnil E hE)
    (object p γ π hπ hIC hpnil n hJn En hEn)
    (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).map
    (RingHom.id C)
    (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).base_comm
    (by simpa only [RingHom.id_comp] using
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).quotient_comm)
    (by simp) F

/-- Each stage of the slot restriction is the crystal's geometric comparison
from the correctly reindexed source quotient stage. -/
theorem slotRestriction_projection (j : Fin (n + 1)) (e : ℕ)
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F e
      (slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j m) =
    CrystallineCrossStage.stageMap γ hIC hpnil hIC hpnil IS γS hc x₀
      eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
      (envelopeObject p γ π hπ hJ hIC hpnil E hE)
      (object p γ π hπ hIC hpnil n hJn En hEn)
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).map
      (RingHom.id C)
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).base_comm
      (by simpa only [RingHom.id_comp] using
        (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).quotient_comm)
      (by simp) F e
      (coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
        (CechCrisCover.crossStageIndex γ hIC hpnil
          (object p γ π hπ hIC hpnil n hJn En hEn) e) m) :=
  CrystallineCrossStage.coefficientMap_projection γ hIC hpnil hIC hpnil IS γS hc x₀
    eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
    (envelopeObject p γ π hπ hJ hIC hpnil E hE)
    (object p γ π hπ hIC hpnil n hJn En hEn)
    (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).map
    (RingHom.id C)
    (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).base_comm
    (by simpa only [RingHom.id_comp] using
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn j).quotient_comm)
    (by simp) F e m

/-- Algebraic scalar extension along the actual tensor slot, mapped to the
actual crystal value by the extension/restriction adjunction. -/
def slotBaseChange (j : Fin (n + 1)) :
    (ModuleCat.extendScalars (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).obj
      (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) ⟶
      envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F :=
  (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).symm
    (ModuleCat.semilinearMapAddEquiv _ _ _
      (slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j))

/-- The algebraic slot comparison sends `1 ⊗ m` to the actual restriction
of `m`. The adjunction unit fixes the scalar-extension convention. -/
theorem slotBaseChange_unit (j : Fin (n + 1))
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    slotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j
      ((ModuleCat.extendRestrictScalarsAdj
        (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).unit.app
          (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) m) =
      slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j m := by
  exact ConcreteCategory.congr_hom
    ((ModuleCat.ExtendRestrictScalarsAdj.homEquiv
      (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).apply_symm_apply
        (ModuleCat.semilinearMapAddEquiv _ _ _
          (slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j))) m

/-- Completed scalar extension along a specified actual tensor slot. The two
instances `n = 1`, `j = 0, 1` are the two sources in Stacks 07JG. -/
def slotCompletedBaseChange (j : Fin (n + 1)) : ModuleCat.{u} (ring p En) :=
  ModuleCat.of (ring p En) (AdicCompletion (Ideal.span {(p : ring p En)})
    ((ModuleCat.extendScalars (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).obj
      (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)))

/-- The PD polynomial coordinate ring acts on the actual tensor-envelope
coefficients through the inverse of the specified canonical comparison.
The coefficient object is always the actual crystalline inverse limit. -/
def coefficients : ModuleCat.{u} (targetAlgebra p E n) :=
  (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).obj
    (envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F)

/-- The actual quotient-stage coefficient system in PD coordinates. -/
abbrev system : ℕᵒᵖ ⥤ ModuleCat.{u} (targetAlgebra p E n) :=
  coefficientSystem p γ (MvPolynomial.TensorPower.diagonal A ι π n)
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
    IS γS hc x₀ eX heX hI hγ F ⋙
      ModuleCat.restrictScalars
        (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)

/-- The inverse-limit cone retains exactly the geometric stage projections. -/
def cone : Limits.Cone (system p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :=
  (ModuleCat.restrictScalars
    (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).mapCone
      (Limits.limit.cone (coefficientSystem p γ (MvPolynomial.TensorPower.diagonal A ι π n)
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
        IS γS hc x₀ eX heX hI hγ F))

/-- Restriction of scalars preserves limits, so the coordinate coefficients
are the inverse limit of actual crystalline values, also as modules. -/
def isLimit : Limits.IsLimit
    (cone p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :=
  isLimitOfPreserves (ModuleCat.restrictScalars
    (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn))
      (Limits.limit.isLimit (coefficientSystem p γ (MvPolynomial.TensorPower.diagonal A ι π n)
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
        IS γS hc x₀ eX heX hI hγ F))

/-- Restricting the coordinate action to the completed base envelope recovers
its actual zeroth-slot action on crystalline coefficients. -/
theorem coefficient_smul (r : ring p E)
    (m : coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :
    (algebraMap (ring p E) (targetAlgebra p E n) r) • m =
      ((envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F).smul
        (AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE) r)).hom m := by
  change ((envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F).smul
    (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn
      (algebraMap (ring p E) (targetAlgebra p E n) r))).hom m = _
  exact congrArg (fun r : ring p En ↦
    ((envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F).smul r).hom m)
      ((coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).inv.hom.commutes r)

/-- The actual quotient-stage coefficient module in the same PD coordinates.
The action factors through the tensor envelope's canonical quotient map. -/
def stageCoefficients (e : ℕ) : ModuleCat.{u} (targetAlgebra p E n) :=
  (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).obj
    ((coefficientSystem p γ (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F).obj (op e))

/-- Coordinate change preserves the actual inverse-limit projection. -/
def projection (e : ℕ) :
    coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F ⟶
      stageCoefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F e :=
  (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).map
    (ModuleCat.ofHom (coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F e))

/-- Projection in PD coordinates evaluates the same crystalline coefficient
at the actual shifted quotient stage; the carrier is unchanged. -/
theorem projection_apply (e : ℕ)
    (m : coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :
    projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F e m =
      coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π n)
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
        IS γS hc x₀ eX heX hI hγ F e m := rfl

/-- Actual quotient-stage values determine a coefficient in PD coordinates. -/
theorem ext
    (x y : coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F)
    (h : ∀ e : ℕ,
      projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F e x =
        projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F e y) : x = y := by
  apply Concrete.isLimit_ext
    (system p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F)
    (isLimit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) x y
  intro e
  exact h e.unop

variable [hcrystal : IsCrystal F] [hqc : IsLocallyQuasiCoherent F]

/-- Changing to PD polynomial coordinates preserves completeness: both
principal-adic filtrations are the integer `p`-power filtration on the same
additive coefficient group. -/
theorem coefficients_isAdicComplete :
    IsAdicComplete (Ideal.span {(p : targetAlgebra p E n)})
      (coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) := by
  have hcomplete := coefficientModule_isAdicComplete p γ
    (MvPolynomial.TensorPower.diagonal A ι π n)
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
    IS γS hc x₀ eX heX hI hγ F
  have hinteger : IsAdicComplete (Ideal.span {(p : ℤ)})
      (envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :=
    (IsAdicComplete.map_algebraMap_iff (S := ring p En) (Ideal.span {(p : ℤ)})
      (envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F)).mp
        (by simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using hcomplete)
  simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
    (IsAdicComplete.map_algebraMap_iff (S := targetAlgebra p E n)
    (Ideal.span {(p : ℤ)})
    (coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F)).mpr hinteger

/-- The specified canonical completion map of the actual tensor-envelope
coefficient module. Its inverse below is governed by this map alone. -/
def envelopeCoefficientsCompletionMap :
    envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F ⟶
      ModuleCat.of (ring p En) (AdicCompletion (Ideal.span {(p : ring p En)})
        (envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F)) :=
  ModuleCat.ofHom (R := ring p En)
    (AdicCompletion.of (R := ring p En) (Ideal.span {(p : ring p En)})
      (envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F))

/-- Completeness makes this specified canonical map invertible; no tensor-slot
base-change isomorphism is assumed by this statement. -/
theorem envelopeCoefficientsCompletionMap_isIso :
    IsIso (envelopeCoefficientsCompletionMap p γ π hπ hIC hpnil n hJn En hEn
      IS γS hc x₀ eX heX hI hγ F) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact AdicCompletion.of_bijective_iff.mpr
    (coefficientModule_isAdicComplete p γ
      (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F)

/-- Complete the actual slot comparison and return to the complete crystal
value using the inverse of its canonical completion map. This constructs the
forward comparison without assuming it is an isomorphism. -/
def slotCompletedComparison (j : Fin (n + 1)) :
    slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j ⟶
      envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F := by
  letI := envelopeCoefficientsCompletionMap_isIso p γ π hπ hIC hpnil n hJn En hEn
    IS γS hc x₀ eX heX hI hγ F
  exact ModuleCat.ofHom
    ((AdicCompletion.map (Ideal.span {(p : ring p En)})
      (slotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom).restrictScalars (ring p En)) ≫
      inv (envelopeCoefficientsCompletionMap p γ π hπ hIC hpnil n hJn En hEn
        IS γS hc x₀ eX heX hI hγ F)

/-- On the dense algebraic scalar extension, the completed comparison is
exactly the scalar extension of the crystal's geometric slot restriction. -/
theorem slotCompletedComparison_of (j : Fin (n + 1))
    (t : (ModuleCat.extendScalars (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).obj
      (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F)) :
    slotCompletedComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j
      (AdicCompletion.of (Ideal.span {(p : ring p En)}) _ t) =
      slotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j t := by
  let f := envelopeCoefficientsCompletionMap p γ π hπ hIC hpnil n hJn En hEn
    IS γS hc x₀ eX heX hI hγ F
  letI : IsIso f := envelopeCoefficientsCompletionMap_isIso p γ π hπ hIC hpnil n hJn En hEn
    IS γS hc x₀ eX heX hI hγ F
  change (inv f) (AdicCompletion.map (Ideal.span {(p : ring p En)})
    (slotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom
      (AdicCompletion.of _ _ t)) = _
  rw [AdicCompletion.map_of]
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply, f,
    envelopeCoefficientsCompletionMap, ModuleCat.hom_ofHom] using
    ConcreteCategory.congr_hom (IsIso.hom_inv_id f)
    (slotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j t)

/-- On `1 ⊗ m`, the completed comparison is the actual geometric slot
restriction, whose quotient-stage formula is `slotRestriction_projection`. -/
theorem slotCompletedComparison_unit (j : Fin (n + 1))
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    slotCompletedComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j
      (AdicCompletion.of (Ideal.span {(p : ring p En)}) _
        ((ModuleCat.extendRestrictScalarsAdj
          (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).unit.app
            (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) m)) =
      slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j m := by
  rw [slotCompletedComparison_of, slotBaseChange_unit]


include hcrystal hqc in
/-- The crystal property and affine quasi-coherence make this specified
completed slot comparison invertible. This is distinct from completeness of
its target. The only inverse used below is the inverse of this map (D1). -/
theorem slotCompletedComparison_isIso (j : Fin (n + 1)) :
    IsIso (slotCompletedComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j) := sorry

/-- The isomorphism attached to the specified actual slot comparison. -/
def slotComparisonIso (j : Fin (n + 1)) :
    slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j ≅
      envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F := by
  letI := slotCompletedComparison_isIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j
  exact asIso (slotCompletedComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j)

/-- Change from slot i to slot j through the actual common crystal value.
For n = 1, i = 0, j = 1 this is the stratification c of Stacks 07JG. -/
def slotTransition (i j : Fin (n + 1)) :
    slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i ≅
      slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j :=
  slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i ≪≫ (slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).symm

/-- Applying the target comparison to a transition recovers the source comparison. -/
theorem slotTransition_comparison (i j : Fin (n + 1)) :
    (slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j).hom ≫
        (slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom =
      (slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i).hom := by
  simp [slotTransition, Category.assoc]

/-- On any tensor envelope the transition from i through j to k equals
that directly from i to k. In degree two this is the 01/12/02 cocycle. -/
theorem slotTransition_cocycle (i j k : Fin (n + 1)) :
    slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j ≪≫ slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j k =
      slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i k := by
  ext
  simp [slotTransition, Category.assoc]

/-- The completed tensor unit in the actual slot base change. -/
def slotCompletedUnit (j : Fin (n + 1))
    (x : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j :=
  AdicCompletion.of (Ideal.span {(p : ring p En)}) _
    ((ModuleCat.extendRestrictScalarsAdj
      (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn j)).unit.app
        (coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) x)

/-- The transition is characterized on completed tensor units by the
geometric restriction in its source slot. -/
theorem slotTransition_unit (i j : Fin (n + 1))
    (x : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    (slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom
      ((slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j).hom (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i x)) =
      slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i x := by
  have h := ConcreteCategory.congr_hom
    (slotTransition_comparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j) (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i x)
  exact h.trans (slotCompletedComparison_unit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i x)

/-- The quotient-stage calculation of a transition on a completed tensor unit.
The target comparison returns exactly the geometric source-slot comparison. -/
theorem slotTransition_projection (i j : Fin (n + 1)) (e : ℕ)
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F e
      ((slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom
        ((slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j).hom (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i m))) =
    CrystallineCrossStage.stageMap γ hIC hpnil hIC hpnil IS γS hc x₀
      eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
      (envelopeObject p γ π hπ hJ hIC hpnil E hE)
      (object p γ π hπ hIC hpnil n hJn En hEn)
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn i).map
      (RingHom.id C)
      (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn i).base_comm
      (by simpa only [RingHom.id_comp] using
        (slotMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn i).quotient_comm)
      (by simp) F e
      (coefficientProjection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
        (CechCrisCover.crossStageIndex γ hIC hpnil
          (object p γ π hπ hIC hpnil n hJn En hEn) e) m) := by
  rw [slotTransition_unit]
  exact slotRestriction_projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i e m

/-- The same actual completed slot comparison, now over the PD polynomial
coordinate ring via the specified inverse coordinate comparison. -/
def slotCoordinateComparison (j : Fin (n + 1)) :
    (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).obj
      (slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j) ⟶
      coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F :=
  (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).map
    (slotCompletedComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j)


section PolynomialTensor

local notation "R" => ring p E
local notation "M" => coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
local notation "V" => coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F

/-- Actual tensor-envelope coefficients, restricted through the polynomial
coefficient inclusion. This is the zeroth-slot action, not the last-slot action. -/
def polynomialCoefficientModule : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars (algebraMap R (targetAlgebra p E n))).obj V

local notation "V₀" => polynomialCoefficientModule p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F

/-- The actual completed tensor with multivariable divided-power polynomials. -/
abbrev polynomialTensor :=
  DPPolynomial.Completion.ModuleCompletion R (ι × Fin n) M (Ideal.span {(p : R)})

set_option maxHeartbeats 1000000 in
/-- A specified monomial acts on the geometric zeroth-slot restriction. -/
def polynomialMonomial (K : (ι × Fin n) →₀ ℕ) (m : M) : V₀ := by
  let monomial : DPPolynomial R (ι × Fin n) :=
    DPPolynomial.Coefficients.monomial R (ι × Fin n) K
  let completedMonomial : AdicCompletion
      (Ideal.span {(p : DPPolynomial R (ι × Fin n))}) (DPPolynomial R (ι × Fin n)) :=
    AdicCompletion.of (Ideal.span {(p : DPPolynomial R (ι × Fin n))})
      (DPPolynomial R (ι × Fin n)) monomial
  let scalar : ring p En :=
    coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn completedMonomial
  let restricted : envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F :=
    slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F 0 m
  exact scalar • restricted

/-- Balancing uses the zeroth-slot coefficient inclusion in the specified
coordinate comparison. No linearity of the Taylor operators over `R` is claimed. -/
theorem polynomialMonomial_smul (K : (ι × Fin n) →₀ ℕ) (r : R) (m : M) :
    polynomialMonomial p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F K (r • m) =
      r • polynomialMonomial p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F K m := by
  let scalar := coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn
    (AdicCompletion.of (Ideal.span {(p : DPPolynomial R (ι × Fin n))}) _
      (DPPolynomial.Coefficients.monomial R (ι × Fin n) K))
  change scalar • (slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F 0 (r • m)) =
    coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn
      (algebraMap R (targetAlgebra p E n) r) •
        (scalar • slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F 0 m)
  rw [LinearMap.map_smulₛₗ]
  change scalar • (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0 r) • _ =
    (coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).inv.hom
      (algebraMap R (targetAlgebra p E n) r) • (scalar • _)
  rw [(coordinateComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn).inv.hom.commutes]
  change scalar • (slotRingMap p γ π hπ hJ hIC hpnil E hE n hJn En hEn 0 r) • _ =
    AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE) r • (scalar • _)
  rw [RingHom.congr_fun (slotRingMap_zero p γ π hπ hJ hIC hpnil E hE n hJn En hEn) r]
  exact smul_comm scalar (AdicCompletion.Nat.map p (baseToTensor E π hJ n hJn En hE) r)
    (slotRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F 0 m)

/-- Monomial synthesis into the actual geometric coefficient module. -/
def polynomialSynthesis : (((ι × Fin n) →₀ ℕ) →₀ M) →ₗ[R] V₀ :=
  Finsupp.lsum R fun K ↦
    { toFun := polynomialMonomial p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F K
      map_add' := by
        intro x y
        simp only [polynomialMonomial, map_add, smul_add]
      map_smul' := polynomialMonomial_smul p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F K }

/-- Synthesis on a singleton is exactly the specified geometric monomial. -/
@[simp] theorem polynomialSynthesis_single (K : (ι × Fin n) →₀ ℕ) (m : M) :
    polynomialSynthesis p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F (Finsupp.single K m) =
      polynomialMonomial p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F K m := by
  rw [polynomialSynthesis, Finsupp.lsum_single]
  rfl

/-- Complete the concrete monomial synthesis on the actual module tensor.
Its inverse below is tied to this map, with no arbitrary comparison parameter. -/
def polynomialTensorComparison :
    ModuleCat.of R (polynomialTensor p γ π hπ hJ hIC hpnil E hE n IS γS hc x₀ eX heX hI hγ F) ⟶
      ModuleCat.of R (AdicCompletion (Ideal.span {(p : R)}) V₀) :=
  ModuleCat.ofHom ((AdicCompletion.map (Ideal.span {(p : R)})
    ((polynomialSynthesis p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F).comp
      (DPPolynomial.Coefficients.moduleCoefficients R (ι × Fin n) M))).restrictScalars R)

include hcrystal hqc in
/-- The specified completed monomial comparison is an isomorphism by the
actual crystal slot comparison and the polynomial coordinate comparison (D1). -/
theorem polynomialTensorComparison_isIso :
    IsIso (polynomialTensorComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) := sorry

/-- Expand actual geometric coefficients in completed polynomial tensors,
using only the inverse of the specified monomial comparison. -/
def polynomialExpansion : V₀ →+
    polynomialTensor p γ π hπ hJ hIC hpnil E hE n IS γS hc x₀ eX heX hI hγ F := by
  letI := polynomialTensorComparison_isIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F
  exact (inv (polynomialTensorComparison p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F)).hom.toAddMonoidHom.comp
    (AdicCompletion.of (Ideal.span {(p : R)}) V₀).toAddMonoidHom

end PolynomialTensor

section Reindex

variable (m : ℕ) {Jm : Ideal (MvPolynomial.TensorPower.carrier A ι m)}
variable (hJm : Jm = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π m).toRingHom)
variable {hIJm : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι m)) I ≤ Jm}
variable (Em : DividedPowerEnvelope I γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι m)) Jm hIJm)
variable (hEm : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι m)) hIJm Em)

/-- Reindex the completed envelope by the explicit PD coordinate substitution. -/
def reindexRingMap (σ : Fin (n + 1) → Fin (m + 1)) : ring p En →+* ring p Em :=
  completedReindexRingHom γ π hJ E hE n hJn En hEn m hJm Em p σ


/-- On each dense polynomial slot, completed reindexing is exactly the
specified target slot; this also specifies the 01, 12 and 02 ring maps. -/
theorem reindexRingMap_slot (σ : Fin (n + 1) → Fin (m + 1))
    (j : Fin (n + 1)) (f : MvPolynomial ι A) :
    reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ
      (AdicCompletion.of (Ideal.span {(p : En.D)}) En.D
        (En.toD (MvPolynomial.TensorPower.slot A ι n j f))) =
    AdicCompletion.of (Ideal.span {(p : Em.D)}) Em.D
      (Em.toD (MvPolynomial.TensorPower.slot A ι m (σ j) f)) := by
  rw [reindexRingMap, completedReindexRingHom_of, reindexEnvelope_slot]

/-- Maps into a p-nilpotent ring agree if they agree on the original envelope. -/
private theorem reindexCompletion_hom_ext {S T : Type u} [CommRing S] [CommRing T]
    (q : ℕ) (hq : IsNilpotent (q : T))
    (f g : AdicCompletion (Ideal.span {(q : S)}) S →+* T)
    (h : f.comp (algebraMap S _) = g.comp (algebraMap S _)) : f = g := by
  obtain ⟨k, hk⟩ := hq
  have hkill (a : AdicCompletion (Ideal.span {(q : S)}) S →+* T) :
      Ideal.map (algebraMap S _) (Ideal.span {(q : S)} ^ k) ≤ RingHom.ker a := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_iff_mem]
    change a (algebraMap S _ ((q : S) ^ k)) = 0
    simpa only [map_pow, map_natCast] using hk
  apply RingHom.ext
  intro x
  let r := AdicCompletion.toQuotient (Ideal.span {(q : S)})
    (Ideal.span {(q : S)} ^ k) k le_rfl
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (r x)
  have hx : x - algebraMap S _ s ∈
      Ideal.map (algebraMap S _) (Ideal.span {(q : S)} ^ k) := by
    rw [AdicCompletion.map_eq_ker_toQuotient (Ideal.span {(q : S)})
      (Ideal.span {(q : S)} ^ k) (Submodule.fg_span_singleton _) k le_rfl,
      RingHom.mem_ker, map_sub]
    apply sub_eq_zero.mpr
    exact hs.symm.trans (RingHom.congr_fun
      (AdicCompletion.toQuotient_comp_algebraMap (Ideal.span {(q : S)})
        (Ideal.span {(q : S)} ^ k) k le_rfl) s).symm
  have hf : f x = f (algebraMap S _ s) :=
    sub_eq_zero.mp (by simpa only [map_sub] using RingHom.mem_ker.mp (hkill f hx))
  have hg : g x = g (algebraMap S _ s) :=
    sub_eq_zero.mp (by simpa only [map_sub] using RingHom.mem_ker.mp (hkill g hx))
  exact hf.trans ((RingHom.congr_fun h s).trans hg.symm)

private theorem reindexToBot_isDPMorphism
    {R S : Type u} [CommRing R] [CommRing S] {K : Ideal R}
    (δ : DividedPowers K) (q : R →+* S) (hq : K ≤ RingHom.ker q) :
    DividedPowers.IsDPMorphism δ (dividedPowersBot S) q := by
  apply (DividedPowers.isDPMorphism_iff _ _ _).mpr
  refine ⟨?_, ?_⟩
  · rw [Ideal.map_le_iff_le_comap]
    exact hq
  · intro k hk x hx
    rw [RingHom.mem_ker.mp (hq hx), (dividedPowersBot S).dpow_eval_zero hk,
      RingHom.mem_ker.mp (hq (δ.dpow_mem hk hx))]

/-- Compatibility of the specified reindexing with the completed divided
powers, structural map and quotient. The proof uses the dense envelope
formula and the uniqueness of the universal envelope lift. -/
theorem reindexRingMap_compatibility (σ : Fin (n + 1) → Fin (m + 1)) :
    DividedPowers.IsDPMorphism
      (object p γ π hπ hIC hpnil n hJn En hEn).B.dividedPowers
      (object p γ π hπ hIC hpnil m hJm Em hEm).B.dividedPowers
      (reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ) ∧
    (reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ).comp (object p γ π hπ hIC hpnil n hJn En hEn).base.toRingHom = (object p γ π hπ hIC hpnil m hJm Em hEm).base.toRingHom ∧
    (object p γ π hπ hIC hpnil m hJm Em hEm).toC.comp (reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ) = (object p γ π hπ hIC hpnil n hJn En hEn).toC := by
  let Xn := object p γ π hπ hIC hpnil n hJn En hEn
  let Xm := object p γ π hπ hIC hpnil m hJm Em hEm
  let f := reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ
  let ψ := reindexEnvelope γ π hJ E hE n hJn En hEn m hJm Em σ
  have hf : f.comp (algebraMap En.D (ring p En)) =
      (algebraMap Em.D (ring p Em)).comp ψ.toRingHom := by
    apply RingHom.ext
    intro x
    exact completedReindexRingHom_of γ π hJ E hE n hJn En hEn m hJm Em p σ x
  have hψbase : ψ.toRingHom.comp En.base.toRingHom = Em.base.toRingHom := by
    rw [En.base_toD, Em.base_toD]
    ext a
    have h := reindexEnvelope_toRingHom_slot γ π hJ E hE n hJn En hEn m hJm Em σ 0
      (MvPolynomial.C a)
    simpa only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes] using h
  have hDP : DividedPowers.IsDPMorphism Xn.B.dividedPowers Xm.B.dividedPowers f := by
    apply DividedPowers.IsDPMorphism.of_comp En.D.dividedPowers
      Xn.B.dividedPowers Xm.B.dividedPowers (algebraMap En.D (ring p En)) f
      (AdicCompletion.map_eq_ker_toQuotient (Ideal.span {(p : En.D)}) En.D.ideal
        (Submodule.fg_span_singleton _) _
        (bound_le p γ (MvPolynomial.TensorPower.diagonal A ι π n) hJn hpnil En)).symm
      (envelopeCompletionDividedPowers_isDPMorphism En _ _)
    rw [hf]
    exact (envelopeCompletionDividedPowers_isDPMorphism Em _ _).comp _ ψ.isDPMorphism
  have hbase : f.comp Xn.base.toRingHom = Xm.base.toRingHom := by
    change f.comp ((algebraMap En.D (ring p En)).comp En.base.toRingHom) =
      (algebraMap Em.D (ring p Em)).comp Em.base.toRingHom
    rw [← RingHom.comp_assoc, hf, RingHom.comp_assoc, hψbase]
  refine ⟨hDP, hbase, ?_⟩
  apply reindexCompletion_hom_ext p hpnil
  rw [RingHom.comp_assoc, hf, ← RingHom.comp_assoc]
  have hqn : Xn.toC.comp (algebraMap En.D (ring p En)) =
      envelopeToC (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn En hEn :=
    by
      change ((Ideal.Quotient.lift En.D.ideal _ _).comp
        (AdicCompletion.toQuotient _ _ _ _)).comp (algebraMap En.D (ring p En)) = _
      rw [RingHom.comp_assoc, AdicCompletion.toQuotient_comp_algebraMap]
      exact Ideal.Quotient.lift_comp_mk _ _ _
  have hqm : Xm.toC.comp (algebraMap Em.D (ring p Em)) =
      envelopeToC (MvPolynomial.TensorPower.diagonal A ι π m).toRingHom
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ m) hJm Em hEm :=
    by
      change ((Ideal.Quotient.lift Em.D.ideal _ _).comp
        (AdicCompletion.toQuotient _ _ _ _)).comp (algebraMap Em.D (ring p Em)) = _
      rw [RingHom.comp_assoc, AdicCompletion.toQuotient_comp_algebraMap]
      exact Ideal.Quotient.lift_comp_mk _ _ _
  rw [hqn, hqm]
  let qn := envelopeToC (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn En hEn
  let qm := envelopeToC (MvPolynomial.TensorPower.diagonal A ι π m).toRingHom
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ m) hJm Em hEm
  have hqmDP : DividedPowers.IsDPMorphism Em.D.dividedPowers (dividedPowersBot C) qm :=
    reindexToBot_isDPMorphism _ _ (envelopeToC_ideal (MvPolynomial.TensorPower.diagonal A ι π m).toRingHom
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ m) hJm Em hEm)
  have hqnDP : DividedPowers.IsDPMorphism En.D.dividedPowers (dividedPowersBot C) qn :=
    reindexToBot_isDPMorphism _ _ (envelopeToC_ideal (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn En hEn)
  have hqmBase : qm.comp Em.base.toRingHom = algebraMap A C := by
    rw [Em.base_toD, ← RingHom.comp_assoc, envelopeToC_comp]
    exact (MvPolynomial.TensorPower.diagonal A ι π m).comp_algebraMap
  have hpres : (qm.comp ψ.toRingHom).comp En.toD =
      (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom := by
    let β : MvPolynomial.TensorPower.carrier A ι n →ₐ[A] C :=
      { (qm.comp ψ.toRingHom).comp En.toD with
        commutes' := fun a ↦ by
          change (((qm.comp ψ.toRingHom).comp En.toD).comp (algebraMap A _)) a = _
          rw [RingHom.comp_assoc, ← En.base_toD, RingHom.comp_assoc, hψbase, hqmBase] }
    apply congrArg AlgHom.toRingHom (show β = MvPolynomial.TensorPower.diagonal A ι π n from ?_)
    apply PiTensorProduct.algHom_ext
    intro j
    apply AlgHom.ext
    intro g
    change qm (ψ.toRingHom (En.toD (MvPolynomial.TensorPower.slot A ι n j g))) =
      MvPolynomial.TensorPower.diagonal A ι π n (MvPolynomial.TensorPower.slot A ι n j g)
    rw [reindexEnvelope_toRingHom_slot]
    exact (RingHom.congr_fun (envelopeToC_comp (MvPolynomial.TensorPower.diagonal A ι π m).toRingHom
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ m) hJm Em hEm) _).trans
      ((MvPolynomial.TensorPower.diagonal_slot A ι π m (σ j) g).trans
        (MvPolynomial.TensorPower.diagonal_slot A ι π n j g).symm)
  change qm.comp ψ.toRingHom = qn
  have heq := (hEn (T := DividedPowerRing.of C ⊥ (dividedPowersBot C))
    (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom
    (envelopePresentationToC_isDPMorphism _ hJn hIJn)
    (envelopePresentationToC_ideal _ hJn)).unique
    (y₁ := DividedPowers.DPMorphism.mk' (hqmDP.comp _ ψ.isDPMorphism))
    (y₂ := DividedPowers.DPMorphism.mk' hqnDP) hpres
    (envelopeToC_comp (MvPolynomial.TensorPower.diagonal A ι π n).toRingHom
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn En hEn)
  exact congrArg DividedPowers.DPMorphism.toRingHom heq

/-- The actual crystalline reindexing; in degrees 1 and 2, pairSlots i j
specifies qij : D(1) → D(2). -/
def reindexMorphism (σ : Fin (n + 1) → Fin (m + 1)) :
    object p γ π hπ hIC hpnil n hJn En hEn ⟶ object p γ π hπ hIC hpnil m hJm Em hEm :=
  let h := reindexRingMap_compatibility p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ
  CompletedCris.Hom.of γ (algebraMap A C) hIC hpnil
    (DividedPowers.DPMorphism.mk' h.1) h.2.1 h.2.2

/-- Actual geometric restriction of completed crystalline coefficients along
an envelope reindexing, with the source stage shifted as required. -/
def reindexRestriction (σ : Fin (n + 1) → Fin (m + 1)) :
    envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F →ₛₗ[reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ]
      envelopeCoefficients p γ π hπ hIC hpnil m hJm Em hEm IS γS hc x₀ eX heX hI hγ F :=
  CrystallineCrossStage.coefficientMap γ hIC hpnil hIC hpnil IS γS hc x₀
    eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
    (object p γ π hπ hIC hpnil n hJn En hEn) (object p γ π hπ hIC hpnil m hJm Em hEm)
    (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).map (RingHom.id C) (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).base_comm
    (by simpa only [RingHom.id_comp] using (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).quotient_comm) (by simp) F

/-- Each quotient stage of the reindexing is the actual crystal comparison
on the corresponding geometric PD morphism. -/
theorem reindexRestriction_projection (σ : Fin (n + 1) → Fin (m + 1)) (e : ℕ)
    (x : envelopeCoefficients p γ π hπ hIC hpnil n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :
    coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π m)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ m) hJm hIC hpnil Em hEm IS γS hc x₀ eX heX hI hγ F e
      (reindexRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F m hJm Em hEm σ x) =
    CrystallineCrossStage.stageMap γ hIC hpnil hIC hpnil IS γS hc x₀
    eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
    (object p γ π hπ hIC hpnil n hJn En hEn) (object p γ π hπ hIC hpnil m hJm Em hEm)
    (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).map (RingHom.id C) (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).base_comm
    (by simpa only [RingHom.id_comp] using (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).quotient_comm) (by simp) F e
      (coefficientProjection p γ (MvPolynomial.TensorPower.diagonal A ι π n)
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn IS γS hc x₀ eX heX hI hγ F
        (CechCrisCover.crossStageIndex γ hIC hpnil (object p γ π hπ hIC hpnil m hJm Em hEm) e) x) :=
  CrystallineCrossStage.coefficientMap_projection γ hIC hpnil hIC hpnil IS γS hc x₀
    eX.hom eX.hom heX heX hI hγ inferInstance inferInstance
    (object p γ π hπ hIC hpnil n hJn En hEn) (object p γ π hπ hIC hpnil m hJm Em hEm)
    (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).map (RingHom.id C) (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).base_comm
    (by simpa only [RingHom.id_comp] using (reindexMorphism p γ π hπ hJ hIC hpnil E hE n hJn En hEn m hJm Em hEm σ).quotient_comm) (by simp) F e x

/-- Reindex a completed slot tensor using the specified comparisons and
the actual geometric restriction. The unit formula below identifies this
with scalar extension along the reindexing ring map. -/
def reindexSlotBaseChange (σ : Fin (n + 1) → Fin (m + 1)) (j : Fin (n + 1)) :
    slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j →ₛₗ[reindexRingMap p γ π hJ E hE n hJn En hEn m hJm Em σ]
      slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE m hJm Em hEm IS γS hc x₀ eX heX hI hγ F (σ j) :=
  ((slotComparisonIso p γ π hπ hJ hIC hpnil E hE m hJm Em hEm IS γS hc x₀ eX heX hI hγ F (σ j)).inv.hom).comp
    ((reindexRestriction p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F m hJm Em hEm σ).comp
      (slotComparisonIso p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j).hom.hom)

/-- On completed tensor units the reindexing fixes the coefficient and
changes only its slot. Together with semilinearity this gives the dense
algebraic tensor formula, and hence the completed scalar-extension map. -/
theorem reindexSlotBaseChange_unit (σ : Fin (n + 1) → Fin (m + 1)) (j : Fin (n + 1))
    (x : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    reindexSlotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F m hJm Em hEm σ j
      (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F j x) =
      slotCompletedUnit p γ π hπ hJ hIC hpnil E hE m hJm Em hEm IS γS hc x₀ eX heX hI hγ F (σ j) x := sorry

/-- The transition commutes with the actual reindexing of completed scalar
extensions. For pairSlots 0 1, 1 2, 0 2 this identifies the three pullbacks
of the degree-one stratification with the corresponding degree-two transitions. -/
theorem slotTransition_reindex (σ : Fin (n + 1) → Fin (m + 1)) (i j : Fin (n + 1))
    (x : slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i) :
    reindexSlotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F m hJm Em hEm σ j
      ((slotTransition p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F i j).hom x) =
    (slotTransition p γ π hπ hJ hIC hpnil E hE m hJm Em hEm IS γS hc x₀ eX heX hI hγ F (σ i) (σ j)).hom
      (reindexSlotBaseChange p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F m hJm Em hEm σ i x) := by
  simp [reindexSlotBaseChange, slotTransition, LinearMap.comp_apply,
    ModuleCat.comp_apply]

end Reindex

section Pairs

variable {J1 : Ideal (MvPolynomial.TensorPower.carrier A ι 1)}
variable (hJ1 : J1 = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π 1).toRingHom)
variable {hIJ1 : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1)) I ≤ J1}
variable (E1 : DividedPowerEnvelope I γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1)) J1 hIJ1)
variable (hE1 : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1)) hIJ1 E1)
variable {J2 : Ideal (MvPolynomial.TensorPower.carrier A ι 2)}
variable (hJ2 : J2 = RingHom.ker (MvPolynomial.TensorPower.diagonal A ι π 2).toRingHom)
variable {hIJ2 : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι 2)) I ≤ J2}
variable (E2 : DividedPowerEnvelope I γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι 2)) J2 hIJ2)
variable (hE2 : DividedPowerEnvelope.IsUniversal γ
  (algebraMap A (MvPolynomial.TensorPower.carrier A ι 2)) hIJ2 E2)

/-- The actual qij : D(1) → D(2), obtained by putting the two source slots
in target positions i and j. -/
def pairMorphism (i j : Fin 3) :=
  reindexMorphism p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 2 hJ2 E2 hE2 (pairSlots i j)

/-- The actual 01 face map. -/
abbrev q01Morphism := pairMorphism p γ π hπ hJ hIC hpnil E hE hJ1 E1 hE1 hJ2 E2 hE2 0 1

/-- The actual 12 face map. -/
abbrev q12Morphism := pairMorphism p γ π hπ hJ hIC hpnil E hE hJ1 E1 hE1 hJ2 E2 hE2 1 2

/-- The actual 02 face map. -/
abbrev q02Morphism := pairMorphism p γ π hπ hJ hIC hpnil E hE hJ1 E1 hE1 hJ2 E2 hE2 0 2

/-- The degree-one stratification c, directed from slot zero to slot one. -/
def stratification := slotTransition p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 0 1

/-- The transition on D(2) identified with qij* c by stratification_pair_pullback. -/
def pairStratification (i j : Fin 3) := slotTransition p γ π hπ hJ hIC hpnil E hE 2 hJ2 E2 hE2 IS γS hc x₀ eX heX hI hγ F i j

/-- Base extension along the actual qij identifies c with the transition
from i to j on D(2). The reindexing has the completed tensor-unit formula
reindexSlotBaseChange_unit and the geometric stage formula
reindexRestriction_projection. -/
theorem stratification_pair_pullback (i j : Fin 3)
    (x : slotCompletedBaseChange p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 0) :
    reindexSlotBaseChange p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 2 hJ2 E2 hE2 (pairSlots i j) 1
      ((stratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1).hom x) =
    (pairStratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ2 E2 hE2 i j).hom
      (reindexSlotBaseChange p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 2 hJ2 E2 hE2 (pairSlots i j) 0 x) :=
  slotTransition_reindex p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 2 hJ2 E2 hE2 (pairSlots i j) 0 1 x

/-- The Stacks 07JG cocycle, with the pullbacks identified by
stratification_pair_pullback: q02* c = q12* c ∘ q01* c. -/
theorem stratification_cocycle :
    pairStratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ2 E2 hE2 0 1 ≪≫
      pairStratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ2 E2 hE2 1 2 =
    pairStratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ2 E2 hE2 0 2 :=
  slotTransition_cocycle p γ π hπ hJ hIC hpnil E hE 2 hJ2 E2 hE2 IS γS hc x₀ eX heX hI hγ F 0 1 2

section Taylor

local notation "R" => ring p E
local notation "M" => coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
local notation "T" => polynomialTensor p γ π hπ hJ hIC hpnil E hE 1 IS γS hc x₀ eX heX hI hγ F
local notation "expand" => polynomialExpansion p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F

/-- Expansion of the inverse of the same geometric stratification. The
coordinate comparison is based at slot zero; hence this expansion has
coefficients `(-1)^|K| θ_K` in `ξ = x(0) - x(1)`. -/
def inverseTaylorExpansion : M →+ T :=
  (expand).comp
    (slotRestriction p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 1).toAddMonoidHom

/-- The expansion really is obtained from the inverse of `stratification`,
with its target compared through the geometric zeroth-slot comparison. -/
theorem inverseTaylorExpansion_stratification (m : M) :
    inverseTaylorExpansion p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 m =
      expand ((slotComparisonIso p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 0).hom
        ((stratification p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1).inv
          (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 1 m))) := by
  symm
  change expand ((slotComparisonIso p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 0).hom
    ((slotTransition p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 1 0).hom
      (slotCompletedUnit p γ π hπ hJ hIC hpnil E hE 1 hJ1 E1 hE1 IS γS hc x₀ eX heX hI hγ F 1 m))) = _
  rw [slotTransition_unit]
  rfl

/-- Taylor extraction from the actual convergent expansion. The sign converts
inverse-stratification coefficients to the forward Taylor convention; the
variables of `coordinateInverse_variable` themselves are unchanged. -/
def taylorCoeff (K : (ι × Fin 1) →₀ ℕ) : M →+ M :=
  let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
  let uncomplete := (LinearEquiv.ofBijective
    (AdicCompletion.of (Ideal.span {(p : R)}) M)
    (AdicCompletion.of_bijective_iff.mpr hcomplete)).symm.toAddMonoidHom
  let extract := (DPPolynomial.Completion.completedModuleCoeff R (ι × Fin 1) M
    (Ideal.span {(p : R)}) K).toAddMonoidHom
  { toFun := fun m ↦ ((-1 : ℤ) ^ (K.sum fun _ k ↦ k)) •
      uncomplete (extract (inverseTaylorExpansion p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 m))
    map_zero' := by rw [map_zero, map_zero, map_zero, smul_zero]
    map_add' := by intros; simp only [map_add, smul_add] }

/-- Actual finite coefficient data at each quotient level. Multiplying by the
Taylor sign does not choose a support or a quotient representative. -/
def taylorStageCoefficients (e : ℕ) (m : M) :
    ((ι × Fin 1) →₀ ℕ) →₀ (M ⧸ ((Ideal.span {(p : R)}) ^ e • ⊤ : Submodule R M)) :=
  (DPPolynomial.Completion.completedModuleStageCoefficients R (ι × Fin 1) M
    (Ideal.span {(p : R)}) e
    (inverseTaylorExpansion p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 m)).sum
      (fun K q ↦ Finsupp.single K (((-1 : ℤ) ^ (K.sum fun _ k ↦ k)) • q))

/-- The finite quotient family is the reduction of the Taylor operators. -/
theorem taylorStageCoefficients_apply (e : ℕ) (m : M) (K : (ι × Fin 1) →₀ ℕ) :
    taylorStageCoefficients p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 e m K =
      Submodule.mkQ ((Ideal.span {(p : R)}) ^ e • ⊤ : Submodule R M)
        (taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 K m) := by
  classical
  let x := inverseTaylorExpansion p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 m
  let c := DPPolynomial.Completion.completedModuleStageCoefficients R (ι × Fin 1) M
    (Ideal.span {(p : R)}) e x
  let a := DPPolynomial.Completion.completedModuleCoeff R (ι × Fin 1) M
    (Ideal.span {(p : R)}) K x
  let uncomplete := LinearEquiv.ofBijective (AdicCompletion.of (Ideal.span {(p : R)}) M)
    (AdicCompletion.of_bijective_iff.mpr
      (coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F))
  have hreduce : Submodule.mkQ ((Ideal.span {(p : R)}) ^ e • ⊤ : Submodule R M)
      (uncomplete.symm a) = c K := by
    have h := congrArg (AdicCompletion.eval (Ideal.span {(p : R)}) M e)
      (uncomplete.apply_symm_apply a)
    change AdicCompletion.eval _ M e
      (AdicCompletion.of (Ideal.span {(p : R)}) M (uncomplete.symm a)) = _ at h
    rw [AdicCompletion.eval_of] at h
    exact h.trans (DPPolynomial.Completion.completedModuleCoeff_eval R (ι × Fin 1) M
      (Ideal.span {(p : R)}) e K x)
  change (c.sum (fun L q ↦ Finsupp.single L (((-1 : ℤ) ^ (L.sum fun _ k ↦ k)) • q))) K =
    Submodule.mkQ ((Ideal.span {(p : R)}) ^ e • ⊤ : Submodule R M)
      (((-1 : ℤ) ^ (K.sum fun _ k ↦ k)) • uncomplete.symm a)
  rw [Finsupp.sum_apply, Finsupp.sum_eq_single K, Finsupp.single_eq_same,
    map_zsmul, hreduce]
  · intro L _ hLK
    exact Finsupp.single_eq_of_ne' hLK
  · intro hzero
    simp

/-- At each quotient level, only finitely many multidegrees survive. There is
no assertion of a single finite support for the entire completed expansion. -/
theorem taylorCoeff_finiteSupport (e : ℕ) (m : M) :
    Set.Finite {K : (ι × Fin 1) →₀ ℕ |
      taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 K m ∉
        (Ideal.span {(p : R)}) ^ e • (⊤ : Submodule R M)} := by
  apply (taylorStageCoefficients p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 e m).support.finite_toSet.subset
  intro K hK
  apply Finsupp.mem_support_iff.mpr
  rw [taylorStageCoefficients_apply]
  exact fun h ↦ hK ((Submodule.Quotient.mk_eq_zero _).mp h)

include hcrystal hqc in
/-- The constant Taylor coefficient is the identity. -/
theorem taylorCoeff_zero :
    taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 0 = AddMonoidHom.id M := sorry

include hcrystal hqc in
/-- Comparing coefficients in the actual 01/12/02 cocycle gives the
composition law. Divided-power coefficients have no binomial factor here. -/
theorem taylorCoeff_comp (K L : (ι × Fin 1) →₀ ℕ) :
    (taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 L).comp
      (taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 K) =
    taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 (K + L) := sorry

include hcrystal hqc in
/-- Pure multidegrees are ordinary iterates of the coordinate partial, with
no factorial or sign correction in the forward Taylor convention. -/
theorem taylorCoeff_single (i : ι) (k : ℕ) :
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
    let conn := connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    ∀ m : M,
      taylorCoeff p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F hJ1 E1 hE1 (Finsupp.single (i, 0) k) m =
        (Connection.Adic.«partial» conn hcomplete (DividedPowerEnvelope.Coordinates.completedCoord E hE p i))^[k] m := sorry

end Taylor

end Pairs

variable {G : CrisModuleSheaf (Spec (.of A)) IS γS hc X x₀}
variable [IsCrystal G] [IsLocallyQuasiCoherent G]

/-- A morphism in PD coordinates is the actual inverse-limit map induced by
the given crystalline module morphism, with the same restricted scalar action. -/
def map (φ : F ⟶ G) :
    coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F ⟶
      coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ G :=
  (ModuleCat.restrictScalars (coordinateInverse p γ π hπ hJ hIC hpnil E hE n hJn En hEn)).map
    (ModuleCat.ofHom (coefficientMap p γ (MvPolynomial.TensorPower.diagonal A ι π n)
      (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
      IS γS hc x₀ eX heX hI hγ F φ))

/-- Every stage of the coordinate-model morphism is exactly the section map
of the original crystalline morphism, rather than an arbitrary linear map. -/
theorem map_projection (φ : F ⟶ G) (e : ℕ)
    (m : coefficients p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F) :
    projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ G e
      (map p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F φ m) =
      coefficientStageMap p γ (MvPolynomial.TensorPower.diagonal A ι π n)
        (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
        IS γS hc x₀ eX heX hI hγ F φ e
        (projection p γ π hπ hJ hIC hpnil E hE n hJn En hEn IS γS hc x₀ eX heX hI hγ F e m) :=
  coefficientMap_π p γ (MvPolynomial.TensorPower.diagonal A ι π n)
    (MvPolynomial.TensorPower.diagonal_surjective A ι π hπ n) hJn hIC hpnil En hEn
    IS γS hc x₀ eX heX hI hγ F φ e m

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope.TensorCoordinates

namespace CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope

section PolynomialCoordinates

variable (p : ℕ) [Fact p.Prime]
variable {A C ι : Type u} [CommRing A] [CommRing C] [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {I : Ideal A} (γ : DividedPowers I)
variable (π : MvPolynomial ι A →ₐ[A] C) (hπ : Function.Surjective π)
variable {J : Ideal (MvPolynomial ι A)} (hJ : J = RingHom.ker π.toRingHom)
variable (hIC : Ideal.map (algebraMap A C) I = ⊥) (hpnil : IsNilpotent (p : C))
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)

omit [Fact p.Prime]
    [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A] in
/-- Completed polynomial coordinates have finite support modulo the actual
power submodule over the completed ring, for every adic level. -/
theorem completedCoord_finiteSupport_smul (n : ℕ)
    (ω : DividedPowerEnvelope.Coordinates.completedForms E p) :
    Set.Finite {i : ι | DividedPowerEnvelope.Coordinates.completedCoord E hE p i ω ∉
      (Ideal.span {(p : ring p E)}) ^ n •
        (⊤ : Submodule (ring p E) (ring p E))} := by
  have hsupport : Set.Finite {i : ι |
      AdicCompletion.eval (Ideal.span {(p : E.D)}) E.D n
        (DividedPowerEnvelope.Coordinates.completedCoord E hE p i ω) ≠ 0} := by
    have hcoord (i : ι) :
        DividedPowerEnvelope.Coordinates.completedCoord E hE p i =
          AdicCompletion.map (Ideal.span {(p : E.D)})
            ((DividedPowerEnvelope.Coordinates.basis E hE).coord i) := by
      -- The coordinate is either the direct extension or its completed direct-sum
      -- factorization; functoriality identifies the latter with the former.
      first
      | rfl
      | exact AdicCompletion.map_comp (Ideal.span {(p : E.D)})
          (DividedPowerEnvelope.Coordinates.basis E hE).repr.toLinearMap (Finsupp.lapply i)
    simp_rw [hcoord]
    change Set.Finite {i : ι |
      ((DividedPowerEnvelope.Coordinates.basis E hE).coord i).reduceModIdeal
        ((Ideal.span {(p : E.D)}) ^ n) (ω.val n) ≠ 0}
    induction ω.val n using Quotient.inductionOn' with
    | h x =>
      apply ((DividedPowerEnvelope.Coordinates.basis E hE).repr x).support.finite_toSet.subset
      intro i hi
      apply Finsupp.mem_support_iff.mpr
      intro hzero
      apply hi
      change Submodule.Quotient.mk ((DividedPowerEnvelope.Coordinates.basis E hE).repr x i) = 0
      rw [hzero]
      rfl
  apply hsupport.subset
  intro i hi
  by_contra h
  have heval : AdicCompletion.eval (Ideal.span {(p : E.D)}) E.D n
      (DividedPowerEnvelope.Coordinates.completedCoord E hE p i ω) = 0 := by
    simpa only [Set.mem_setOf_eq, not_not] using h
  have hmem : DividedPowerEnvelope.Coordinates.completedCoord E hE p i ω ∈
      (Ideal.span {(p : E.D)}) ^ n • (⊤ : Submodule E.D (ring p E)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval
      (Submodule.fg_span_singleton (p : E.D))]
    exact heval
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨r, _, hr⟩ := hmem
  apply hi
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨r, Submodule.mem_top, ?_⟩
  simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hr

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

/-- Coordinatewise quasi-nilpotence of the stage-induced crystalline connection
follows from finite support of its Taylor coefficients modulo `p` and their
identification with coordinate iterates (Stacks 07JG). -/
theorem connection_isTopologicallyQuasiNilpotent :
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
    let conn := connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let coord := DividedPowerEnvelope.Coordinates.completedCoord E hE p
    Connection.Adic.IsTopologicallyQuasiNilpotent conn hcomplete coord := by
  letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
  let π₁ := MvPolynomial.TensorPower.diagonal A ι π 1
  have hI₁ : Ideal.map (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1)) I ≤
      RingHom.ker π₁.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change π₁ (algebraMap A _ a) = 0
    rw [AlgHom.commutes]
    exact Ideal.mem_bot.mp (hIC ▸ Ideal.mem_map_of_mem (algebraMap A C) ha)
  let E₁ := DividedPowerEnvelope.canonical γ
    (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1))
    (RingHom.ker π₁.toRingHom) hI₁
  have hE₁ : DividedPowerEnvelope.IsUniversal γ
      (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1)) hI₁ E₁ :=
    DividedPowerEnvelope.canonical_isUniversal γ
      (algebraMap A (MvPolynomial.TensorPower.carrier A ι 1))
      (RingHom.ker π₁.toRingHom) hI₁
  dsimp only [Connection.Adic.IsTopologicallyQuasiNilpotent]
  intro m i
  have hfinite := TensorCoordinates.taylorCoeff_finiteSupport
    p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F rfl E₁ hE₁ 1 m
  have hinj : Function.Injective
      (fun k : ℕ ↦ Finsupp.single (i, (0 : Fin 1)) k) := by
    intro k l h
    simpa using congrArg (fun f : (ι × Fin 1) →₀ ℕ ↦ f (i, 0)) h
  apply (hfinite.preimage hinj.injOn).subset
  intro k hk
  change TensorCoordinates.taylorCoeff
    p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F rfl E₁ hE₁
      (Finsupp.single (i, 0) k) m ∉ _
  rw [TensorCoordinates.taylorCoeff_single, pow_one]
  exact hk

/-- The first derivative of every actual crystalline coefficient has finite
coordinate support at every adic level, without a finite-generation hypothesis. -/
theorem connection_partial_finiteSupport
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) (n : ℕ) :
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
    let conn := connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let coord := DividedPowerEnvelope.Coordinates.completedCoord E hE p
    Set.Finite {i : ι | Connection.Adic.«partial» conn hcomplete (coord i) m ∉
      (Ideal.span {(p : ring p E)}) ^ n • (⊤ : Submodule (ring p E) _)} := by
  letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
  exact Connection.Adic.partial_finiteSupport _ _ _ n
    (completedCoord_finiteSupport_smul (p := p) (γ := γ) (E := E) (hE := hE) n) m

/-- Coordinate laws for the actual inverse-limit crystalline connection, in the
completed direct-sum coordinates of the polynomial envelope. The first derivative
has finite support at every adic level; this is stronger than pointwise nilpotence. -/
theorem connection_coordinate_laws :
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
    let conn := connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let coord := DividedPowerEnvelope.Coordinates.completedCoord E hE p
    Connection.Adic.IsTopologicallyQuasiNilpotent conn hcomplete coord ∧
      ∀ (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) (n : ℕ),
        Set.Finite {i : ι | Connection.Adic.«partial» conn hcomplete (coord i) m ∉
          (Ideal.span {(p : ring p E)}) ^ n • (⊤ : Submodule (ring p E) _)} := by
  exact ⟨connection_isTopologicallyQuasiNilpotent p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F,
    connection_partial_finiteSupport p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F⟩

/-- The polynomial-coordinate form of Stacks 07JE for the same actual coefficients
and stage-induced connection, with joint finiteness of indices and positive powers. -/
theorem connection_finite_positiveIterates
    (m : coefficientModule p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F) :
    letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
    let conn := connection p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let hcomplete := coefficientModule_isAdicComplete p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
    let coord := DividedPowerEnvelope.Coordinates.completedCoord E hE p
    Set.Finite {ik : ι × ℕ | 0 < ik.2 ∧
      (Connection.Adic.«partial» conn hcomplete (coord ik.1))^[ik.2] m ∉
        Ideal.span {(p : ring p E)} • (⊤ : Submodule (ring p E) _)} := by
  letI := DividedPowerEnvelope.Coordinates.baseAlgebra E
  obtain ⟨hqn, hsupport⟩ := connection_coordinate_laws p γ π hπ hJ hIC hpnil E hE IS γS hc x₀ eX heX hI hγ F
  exact hqn.finite_positiveIterates (fun m ↦ by simpa using hsupport m 1) m

end PolynomialCoordinates

end CrystallineModuleSheaf.CrisModuleSheaf.Completed.Envelope

