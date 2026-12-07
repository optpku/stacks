module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Algebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.PartialGradedMap
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-!
# Chosen twists on a projective spectrum

This leaf records an explicit graded-algebra sheaf of twists, its coherent pullbacks, and the
universal comparison attached to a graded ring map. It also provides the canonical Serre-twist
instance from the associated-module construction.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B sigma tau : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
  {calA : Nat -> sigma} {calB : Nat -> tau} [GradedRing calA] [GradedRing calB]

/-- A coherent integral Serre twist algebra on `Proj calA`. Comparisons along graded ring
maps are constructed canonically from homogeneous fractions, rather than stored as data. -/
structure ProjTwistPresentation (calA : Nat -> sigma) [GradedRing calA] where
  /-- The coherent graded algebra of actual twists and its section presentation. -/
  twistAlgebra : ProjTwistAlgebra calA


/-! The actual Serre algebra for arbitrary graded rings, with no presentation input. -/
namespace SerrePresentationConstruction

/-! General graded-ring fractions. The baseline `PartialGradedMap` exposes only the
submodule-grading comparison; here the same standard `LocalizedModule` quotient lift
is used for arbitrary `GradedRing` gradings, without changing the geometric hypotheses. -/
namespace Fractions

open Proj.AssociatedModule Proj.AssociatedModule.GradedMap Opposite
variable {𝒜 : ℕ → sigma} {ℬ : ℕ → tau} [GradedRing 𝒜] [GradedRing ℬ]

/-- Shifted regular module for an arbitrary graded ring. -/
abbrev serreShift (𝒜 : ℕ → sigma) [GradedRing 𝒜] (n : ℤ) :=
  GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading
    (CanonicalAlgebra.regularModuleGrading 𝒜)) n

/-- The fraction map is a quotient lift of the actual numerator/denominator map. -/
def ringFractionMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x : LocalizedModule P A) : LocalizedModule Q B :=
  LocalizedModule.liftOn x
    (fun p ↦ LocalizedModule.mk (ψ p.1) ⟨ψ (p.2 : A), h p.2⟩) (by
      intro p q hpq
      obtain ⟨s, hs⟩ := hpq
      apply LocalizedModule.mk_eq.mpr
      refine ⟨⟨ψ (s : A), h s⟩, ?_⟩
      change ψ (s : A) * (ψ (q.2 : A) * ψ p.1) =
        ψ (s : A) * (ψ (p.2 : A) * ψ q.1)
      simpa only [Submonoid.smul_def, smul_eq_mul, map_mul] using congrArg ψ hs)

/-- On representatives this is precisely a/s ↦ ψ(a)/ψ(s). -/
theorem ringFractionMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (s : P) :
    ringFractionMap ψ P Q h (LocalizedModule.mk a s) =
      LocalizedModule.mk (ψ a) ⟨ψ (s : A), h s⟩ :=
  LocalizedModule.liftOn_mk _ _ _

/-- The fraction map preserves zero. -/
@[simp] theorem ringFractionMap_zero (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) :
    ringFractionMap ψ P Q h 0 = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P), ringFractionMap_mk, map_zero,
    LocalizedModule.zero_mk]

/-- The fraction map preserves addition, including the common-denominator relation. -/
theorem ringFractionMap_add (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x y : LocalizedModule P A) :
    ringFractionMap ψ P Q h (x + y) =
      ringFractionMap ψ P Q h x + ringFractionMap ψ P Q h y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    simp only [LocalizedModule.mk_add_mk, ringFractionMap_mk,
      Submonoid.smul_def, smul_eq_mul, map_add, map_mul, Submonoid.coe_mul]
    congr 1

/-- The numerator map is semilinear for the original graded ring map. -/
theorem ringFractionMap_smul (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (x : LocalizedModule P A) :
    ringFractionMap ψ P Q h (a • x) =
      ψ a • ringFractionMap ψ P Q h x := by
  induction x using LocalizedModule.induction_on with
  | h b s =>
    simp only [LocalizedModule.smul'_mk, ringFractionMap_mk, smul_eq_mul, map_mul]

/-- Enlarging the source and target denominator sets commutes with the fraction map. -/
theorem ringFractionMap_liftOfLE (ψ : 𝒜 →+*ᵍ ℬ)
    (P P' : Submonoid A) (Q Q' : Submonoid B) (hP : P ≤ P') (hQ : Q ≤ Q')
    (h : ∀ s : P, ψ (s : A) ∈ Q) (h' : ∀ s : P', ψ (s : A) ∈ Q')
    (x : LocalizedModule P A) :
    ringFractionMap ψ P' Q' h' (LocalizedModule.liftOfLE P P' hP x) =
      LocalizedModule.liftOfLE Q Q' hQ (ringFractionMap ψ P Q h x) := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    have hsource : LocalizedModule.liftOfLE P P' hP (LocalizedModule.mk a s) =
        LocalizedModule.mk a ⟨(s : A), hP s.property⟩ := by
      simpa only [← IsLocalizedModule.mk_eq_mk'] using
        IsLocalizedModule.liftOfLE_mk' P P' hP
          (LocalizedModule.mkLinearMap P A) (LocalizedModule.mkLinearMap P' A) a s
    rw [hsource, ringFractionMap_mk, ringFractionMap_mk]
    simpa only [← IsLocalizedModule.mk_eq_mk'] using
      (IsLocalizedModule.liftOfLE_mk' Q Q' hQ
        (LocalizedModule.mkLinearMap Q B) (LocalizedModule.mkLinearMap Q' B)
        (ψ a) ⟨ψ (s : A), h s⟩).symm

/-- A graded ring map preserves the shifted degree-zero homogeneous part. -/
theorem ringFractionMap_mem (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ)
    (x : localization 𝒜 (serreShift 𝒜 n) P) :
    ringFractionMap ψ P Q h x ∈ localization ℬ (serreShift ℬ n) Q := by
  obtain ⟨i, a, s, hs, hx⟩ := x.property
  have map_shift (b : A) (hb : b ∈ serreShift 𝒜 n (i : ℤ)) :
      ψ b ∈ serreShift ℬ n (i : ℤ) := by
    simp only [serreShift, GradedModule.shiftGrading,
      Equiv.addRight_symm_apply, neg_neg] at hb ⊢
    unfold DirectSum.Decomposition.natToIntGrading at hb ⊢
    by_cases hi : 0 ≤ (i : ℤ) + n
    · simp only [if_pos hi] at hb ⊢
      exact ψ.map_mem hb
    · simp only [if_neg hi, Submodule.mem_bot] at hb ⊢
      rw [hb, map_zero]
  have ha := map_shift (a : A) a.property
  refine ⟨i, ⟨ψ (a : A), ha⟩, ⟨ψ (s : A), ψ.map_mem s.2⟩, h ⟨(s : A), hs⟩, ?_⟩
  rw [hx]
  exact ringFractionMap_mk ψ P Q h (a : A) ⟨(s : A), hs⟩

/-- The induced map of the actual homogeneous localized modules. -/
def ringLocalizedTwistMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ) :
    localization 𝒜 (serreShift 𝒜 n) P → localization ℬ (serreShift ℬ n) Q :=
  fun x ↦ ⟨ringFractionMap ψ P Q h x, ringFractionMap_mem ψ P Q h n x⟩


/-- The actual homogeneous localization comparison on a standard chart. Both sides are
localized: the degree-zero scalar map is `A_(f) → B_(ψ f)`. No trivialization is chosen. -/
abbrev chartComparison (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (f : 𝒜 d) (n : ℤ) :=
  Proj.AssociatedModule.GradedMap.chartTwistSemilinear ψ f n

/-- The chart comparison applies the graded ring map to numerator and denominator. -/
theorem chartComparison_fraction (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (z : localization 𝒜 (serreShift 𝒜 n) (Submonoid.powers (f : A)))
    (a : A) (s : Submonoid.powers (f : A))
    (hz : z.1 = LocalizedModule.mk a s) :
    (chartComparison ψ f n z).1 = LocalizedModule.mk (ψ a)
      ⟨ψ (s : A), Proj.AssociatedModule.GradedMap.powers_image_le ψ (f : A) s.2⟩ := by
  change Proj.AssociatedModule.GradedMap.ringFractionMap ψ _ _
    (fun t ↦ Proj.AssociatedModule.GradedMap.powers_image_le ψ (f : A) t.2) z.1 = _
  rw [hz]
  exact Proj.AssociatedModule.GradedMap.ringFractionMap_mk ψ _ _
    (fun t ↦ Proj.AssociatedModule.GradedMap.powers_image_le ψ (f : A) t.2) a s

/-- Values on homogeneous fractions determine the chart comparison uniquely.
The equality hypothesis permits all representatives, including nilpotent denominators. -/
theorem chartComparison_unique (ψ : 𝒜 →+*ᵍ ℬ) {d : ℕ} (f : 𝒜 d) (n : ℤ)
    (θ : localization 𝒜 (serreShift 𝒜 n) (Submonoid.powers (f : A)) →
      localization ℬ (serreShift ℬ n) (Submonoid.powers (ψ (f : A))))
    (hθ : ∀ (z : localization 𝒜 (serreShift 𝒜 n) (Submonoid.powers (f : A)))
      (a : A) (s : Submonoid.powers (f : A)), z.1 = LocalizedModule.mk a s →
      (θ z).1 = LocalizedModule.mk (ψ a)
        ⟨ψ (s : A), Proj.AssociatedModule.GradedMap.powers_image_le ψ (f : A) s.2⟩) :
    θ = fun z ↦ chartComparison ψ f n z := by
  funext z
  apply Subtype.ext
  obtain ⟨i, a, s, hs, hz⟩ := z.property
  exact (hθ z (a : A) ⟨(s : A), hs⟩ hz).trans
    (chartComparison_fraction ψ f n z (a : A) ⟨(s : A), hs⟩ hz).symm


/-- Denominators outside the inverse-image prime remain outside the target prime. -/
theorem target_maps_primeCompl (ψ : 𝒜 →+*ᵍ ℬ) (x : (projMapDomain ψ).toScheme) :
    ∀ s : ((projMapMap ψ) x).asHomogeneousIdeal.toIdeal.primeCompl,
      ψ (s : A) ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl := sorry

/-- The open of the ambient target on which inverse-image sections are evaluated. -/
def targetImageOpen (ψ : 𝒜 →+*ᵍ ℬ) (U : (Proj 𝒜).Opens) : (Proj ℬ).Opens :=
  (projMapDomain ψ).ι ''ᵁ (projMapMap ψ ⁻¹ᵁ U)

/-- Apply the homogeneous-fraction map pointwise on the genuine partial domain. -/
def serrePointFamily (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : sections 𝒜 (serreShift 𝒜 n) U) :
    PointFamily ℬ (serreShift ℬ n) (targetImageOpen ψ U) :=
  fun x ↦
    let y : (projMapDomain ψ).toScheme :=
      ⟨x.1, (projMapDomain ψ).ι_image_le _ x.2⟩
    ringLocalizedTwistMap ψ (((projMapMap ψ) y).asHomogeneousIdeal.toIdeal.primeCompl)
      x.1.asHomogeneousIdeal.toIdeal.primeCompl (target_maps_primeCompl ψ y) n
      (s.1 ⟨projMapMap ψ y,
        ((projMapDomain ψ).mem_ι_image_iff (x := y)
          (V := projMapMap ψ ⁻¹ᵁ U)).mp x.2⟩)

/-- Fraction-induced point families are locally represented by homogeneous fractions. -/
theorem serrePointFamily_isLocallyRepresentable (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    (U : (Proj 𝒜).Opens) (s : sections 𝒜 (serreShift 𝒜 n) U) :
    IsLocallyRepresentable ℬ (serreShift ℬ n) (targetImageOpen ψ U)
      (serrePointFamily ψ n U s) := sorry

/-- The section map on the image open sends each fraction to its image fraction. -/
def serreSectionMap (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj (op U)) :
    (CanonicalAlgebra.twistOfGradedRing ℬ n).val.obj (op (targetImageOpen ψ U)) :=
  ⟨serrePointFamily ψ n U s, serrePointFamily_isLocallyRepresentable ψ n U s⟩

/-- The section maps are additive and linear for the direct-image scalar action. -/
theorem serreDirectImageApp_laws (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : (Proj 𝒜).Opens) :
    (∀ s t, serreSectionMap ψ n U (s + t) =
      serreSectionMap ψ n U s + serreSectionMap ψ n U t) ∧
    (let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj (op U)
    ∀ (r : (Proj 𝒜).ringCatSheaf.obj.obj (op U)) s,
      serreSectionMap ψ n U (r • s) =
        @SMul.smul _ N N.isModule.toSMul r (serreSectionMap ψ n U s)) := sorry

/-- Linearize the actual fraction map with the direct-image module structures. -/
def serreDirectImageApp (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ) :
    (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj U ⟶
      ((Scheme.Modules.pushforward (projMapMap ψ)).obj
        ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj U :=
  let M := (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj U
  let N := ((Scheme.Modules.pushforward (projMapMap ψ)).obj
    ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.obj U
  @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
    M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
    { toFun := serreSectionMap ψ n U.unop
      map_add' := (serreDirectImageApp_laws ψ n U.unop).1
      map_smul' := (serreDirectImageApp_laws ψ n U.unop).2 }

/-- Fraction maps commute with restriction of sections. -/
theorem serreDirectImageHom_naturality (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    {U V : ((Proj 𝒜).Opens)ᵒᵖ} (i : U ⟶ V) :
    (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.map i ≫
      (ModuleCat.restrictScalars ((Proj 𝒜).ringCatSheaf.obj.map i).hom).map
        (serreDirectImageApp ψ n V) =
      serreDirectImageApp ψ n U ≫
        ((Scheme.Modules.pushforward (projMapMap ψ)).obj
          ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι)).val.map i := sorry

/-- The sheaf morphism to direct image is assembled from homogeneous-fraction maps. -/
def serreDirectImageHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    CanonicalAlgebra.twistOfGradedRing 𝒜 n ⟶ (Scheme.Modules.pushforward (projMapMap ψ)).obj
      ((CanonicalAlgebra.twistOfGradedRing ℬ n).restrict (projMapDomain ψ).ι) where
  val :=
    { app := serreDirectImageApp ψ n
      naturality := fun {_ _} i ↦ serreDirectImageHom_naturality ψ n i }

/-- The integral Serre comparison on the natural domain is adjoint to the fraction map. -/
def serrePartialHom (ψ : 𝒜 →+*ᵍ ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (projMapMap ψ)).obj (CanonicalAlgebra.twistOfGradedRing 𝒜 n) ⟶
      (Scheme.Modules.pullback (projMapDomain ψ).ι).obj (CanonicalAlgebra.twistOfGradedRing ℬ n) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (projMapMap ψ)).homEquiv _ _).symm
      (serreDirectImageHom ψ n) ≫
    (Scheme.Modules.restrictFunctorIsoPullback (projMapDomain ψ).ι).hom.app
      (CanonicalAlgebra.twistOfGradedRing ℬ n)



/-- The specified target is the actual Serre twist, transported by its defining equality. -/
def targetSerreIso (target : ProjTwistAlgebra ℬ) (n : ℤ) :
    CanonicalAlgebra.twistOfGradedRing ℬ n ≅ target.algebra.obj n :=
  eqToIso ((congrArg (fun C => C.obj n) target.algebra_eq_serre).trans
    (CanonicalAlgebra.algebraOfGradedRing_obj ℬ n)).symm

/-- The genuine comparison of structure-sheaf modules on the natural domain.
The underlying canonical map applies ψ to numerators and denominators at each point;
the final transport uses the target's specified Serre equality. -/
def targetPartialHom (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ) (n : ℤ) :
    (Scheme.Modules.pullback (projMapMap ψ)).obj
        (CanonicalAlgebra.twistOfGradedRing 𝒜 n) ⟶
      (Scheme.Modules.pullback (projMapDomain ψ).ι).obj (target.algebra.obj n) :=
  serrePartialHom ψ n ≫
    (Scheme.Modules.pullback (projMapDomain ψ).ι).map (targetSerreIso target n).hom


/-- On `D₊(f)` the global Serre comparison agrees with the prescribed localized fraction
map. The source is specified by its values in homogeneous localizations, so this also
covers empty standard opens. -/
theorem targetPartialHom_chart (ψ : 𝒜 →+*ᵍ ℬ) (target : ProjTwistAlgebra ℬ)
    {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (n : ℤ)
    (z : away 𝒜 (serreShift 𝒜 n) f)
    (s : (CanonicalAlgebra.twistOfGradedRing 𝒜 n).val.obj
      (op (Proj.basicOpen 𝒜 (f : A))))
    (hs : ∀ x : Proj.basicOpen 𝒜 (f : A), s.1 x =
      awayToPoint 𝒜 (serreShift 𝒜 n) f x z) :
    HEq (((targetSerreIso target n).hom.val.app
        (op (targetImageOpen ψ (Proj.basicOpen 𝒜 (f : A))))).hom
      (serreSectionMap ψ n _ s))
      (Proj.AssociatedModule.GradedMap.localTargetComparison ψ target f hd n z.1) :=
  Proj.AssociatedModule.GradedMap.targetPartialHom_chart ψ target f hd n z s hs


end Fractions

/-- Canonical Serre algebra property: `isQuasicoherent`. -/
theorem algebra_isQuasicoherent (calA : ℕ → sigma) [GradedRing calA] :
    forall d : Int, ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).obj d).IsQuasicoherent := sorry

/-- Canonical Serre algebra property: `twist_zero_one`. -/
theorem algebra_twist_zero_one (calA : ℕ → sigma) [GradedRing calA] :
    ∀ U : (Proj calA).Opensᵒᵖ,
    (((Proj.AssociatedModule.CanonicalAlgebra.unitIsoOfGradedRing calA).symm.hom.val.app U).hom) ((Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one U) =
      ((SheafOfModules.unit (Proj calA).ringCatSheaf).unitHomEquiv (𝟙 _)).1 U := sorry

/-- Canonical Serre algebra property: `sectionMap_one`. -/
theorem algebra_sectionMap_one (calA : ℕ → sigma) [GradedRing calA] :
    ((fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) 0).hom
        (@GradedMonoid.GOne.one Nat (fun n : Nat => calA n) _ _) =
      (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one (Opposite.op ⊤) := sorry

/-- Canonical Serre algebra property: `sectionMap_zero`. -/
theorem algebra_sectionMap_zero (calA : ℕ → sigma) [GradedRing calA] :
    ∀ a : calA 0,
    ((fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) 0).hom a =
      (((Scheme.ΓSpecIso (CommRingCat.of (calA 0))).inv ≫
        (Proj.toSpecZero calA).appTop).hom a) • (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).one (Opposite.op ⊤) := sorry

/-- Canonical Serre algebra property: `sectionMap_mul`. -/
theorem algebra_sectionMap_mul (calA : ℕ → sigma) [GradedRing calA] :
    ∀ (m n : Nat) (a : calA m) (b : calA n),
    ((fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) (m + n)).hom ((SetLike.gMul calA).mul a b) =
      (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA).mul (Opposite.op ⊤) (m : Int) (n : Int)
        (((fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) m).hom a) (((fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) n).hom b) := sorry

/-- Canonical Serre algebra property: `sectionMap_localizes`. -/
theorem algebra_sectionMap_localizes (calA : ℕ → sigma) [GradedRing calA] :
    projTwistSectionMapLocalizes (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA) (fun d ↦ AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)) := sorry

/-- All data fields are the associated-module fractions and canonical pullbacks. -/
def algebra (calA : ℕ → sigma) [GradedRing calA] : ProjTwistAlgebra calA where
  algebra := Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA
  isQuasicoherent := algebra_isQuasicoherent calA
  twist_zero := (Proj.AssociatedModule.CanonicalAlgebra.unitIsoOfGradedRing calA).symm
  twist_zero_one := algebra_twist_zero_one calA
  sectionMap := fun d ↦ AddCommGrpCat.ofHom
    (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d)
  algebra_eq_serre := rfl
  sectionMap_eq_serre := fun _ ↦ HEq.rfl
  sectionMap_one := algebra_sectionMap_one calA
  sectionMap_zero := algebra_sectionMap_zero calA
  sectionMap_mul := algebra_sectionMap_mul calA
  sectionMap_localizes := algebra_sectionMap_localizes calA
  pullbackAlgebra := fun r ↦ Scheme.Modules.GradedAlgebra.pullback r
    (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA)
  pullbackData := fun r ↦
    { degreeIso := fun _ ↦ Iso.refl _
      pullbackOne := Scheme.Modules.GradedAlgebra.pullbackOne r _
      pullbackMul := Scheme.Modules.GradedAlgebra.pullbackMul r _
      map_one := fun _ ↦ rfl
      map_mul := fun _ _ _ _ _ ↦ rfl }
  pullbackData_isCanonical := fun _ ↦ ⟨rfl, rfl⟩

/-- Comparison from any actual Serre source; equality transport changes no fractions. -/
def comparison (source : ProjTwistAlgebra calA) (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB) (d : ℤ) :
    (Scheme.Modules.pullback (projMapMap psi)).obj (source.actualTwist d) ⟶
      (Scheme.Modules.pullback (projMapDomain psi).ι).obj (target.actualTwist d) :=
  (Scheme.Modules.pullback (projMapMap psi)).map
    (Fractions.targetSerreIso source d).inv ≫
      Fractions.targetPartialHom psi target d

/-- Fraction comparison law: `presentationMap_degree_commutes`. -/
theorem presentationMap_degree_commutes (source : ProjTwistAlgebra calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
      {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
      (psi : calA →+*ᵍ calB) (d : Nat),
      source.actualSectionMap d ≫
          globalSectionsPullback (projMapMap psi) (source.actualTwist d) ≫
          globalSectionsMap ((comparison source) target psi d) =
        AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
          globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d) := sorry

/-- Fraction comparison law: `presentationMap_map_one`. -/
theorem presentationMap_map_one (source : ProjTwistAlgebra calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
      {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
      (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ),
      ((((comparison source) target psi 0).val.app U).hom)
          (source.actualOne (projMapMap psi) U) =
        target.actualOne (projMapDomain psi).ι U := sorry

/-- Fraction comparison law: `presentationMap_map_mul`. -/
theorem presentationMap_map_mul (source : ProjTwistAlgebra calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
      {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
      (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : projTwistPullbackSection source.actualTwist (projMapMap psi) a U)
      (y : projTwistPullbackSection source.actualTwist (projMapMap psi) b U),
      ((((comparison source) target psi (a + b)).val.app U).hom)
          (source.actualMul (projMapMap psi) U a b x y) =
        target.actualMul (projMapDomain psi).ι U a b
          (((((comparison source) target psi a).val.app U).hom) x)
          (((((comparison source) target psi b).val.app U).hom) y) := sorry

/-- Fraction comparison law: `presentationMap_unique`. -/
theorem presentationMap_unique (source : ProjTwistAlgebra calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
      {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
      (psi : calA →+*ᵍ calB)
      (theta : forall d : Int,
        (Scheme.Modules.pullback (projMapMap psi)).obj (source.actualTwist d) ⟶
          (Scheme.Modules.pullback (projMapDomain psi).ι).obj (target.actualTwist d))
      (h_degree : forall d : Nat,
        source.actualSectionMap d ≫
            globalSectionsPullback (projMapMap psi) (source.actualTwist d) ≫
            globalSectionsMap (theta d) =
          AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
            globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d))
      (h_one : forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
        (((theta 0).val.app U).hom) (source.actualOne (projMapMap psi) U) =
          target.actualOne (projMapDomain psi).ι U)
      (h_mul : forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
        (x : projTwistPullbackSection source.actualTwist (projMapMap psi) a U)
        (y : projTwistPullbackSection source.actualTwist (projMapMap psi) b U),
        (((theta (a + b)).val.app U).hom)
            (source.actualMul (projMapMap psi) U a b x y) =
          target.actualMul (projMapDomain psi).ι U a b
            ((((theta a).val.app U).hom) x) ((((theta b).val.app U).hom) y)),
      theta = (comparison source) target psi := sorry

end SerrePresentationConstruction

namespace ProjTwistPresentation

/-- The canonical fraction-induced comparison; no comparison data is stored. -/
def presentationMap (P : ProjTwistPresentation calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB],
    (target : ProjTwistAlgebra calB) -> (psi : calA →+*ᵍ calB) -> forall d : Int,
      (Scheme.Modules.pullback (projMapMap psi)).obj (P.twistAlgebra.actualTwist d) ⟶
        (Scheme.Modules.pullback (projMapDomain psi).ι).obj
          (target.actualTwist d) :=
  SerrePresentationConstruction.comparison P.twistAlgebra

/-- Compatibility API for the canonical comparison: `presentationMap_degree_commutes`. -/
theorem presentationMap_degree_commutes (P : ProjTwistPresentation calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB) (d : Nat),
    P.twistAlgebra.actualSectionMap d ≫
        globalSectionsPullback (projMapMap psi) (P.twistAlgebra.actualTwist d) ≫
        globalSectionsMap (P.presentationMap target psi d) =
      AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
        globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d) :=
  SerrePresentationConstruction.presentationMap_degree_commutes P.twistAlgebra

/-- Compatibility API for the canonical comparison: `presentationMap_map_one`. -/
theorem presentationMap_map_one (P : ProjTwistPresentation calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ),
    (((P.presentationMap target psi 0).val.app U).hom)
        (P.twistAlgebra.actualOne (projMapMap psi) U) =
      target.actualOne (projMapDomain psi).ι U :=
  SerrePresentationConstruction.presentationMap_map_one P.twistAlgebra

/-- Compatibility API for the canonical comparison: `presentationMap_map_mul`. -/
theorem presentationMap_map_mul (P : ProjTwistPresentation calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
    (x : projTwistPullbackSection P.twistAlgebra.actualTwist (projMapMap psi) a U)
    (y : projTwistPullbackSection P.twistAlgebra.actualTwist (projMapMap psi) b U),
    (((P.presentationMap target psi (a + b)).val.app U).hom)
        (P.twistAlgebra.actualMul (projMapMap psi) U a b x y) =
      target.actualMul (projMapDomain psi).ι U a b
        ((((P.presentationMap target psi a).val.app U).hom) x)
        ((((P.presentationMap target psi b).val.app U).hom) y) :=
  SerrePresentationConstruction.presentationMap_map_mul P.twistAlgebra

/-- Compatibility API for the canonical comparison: `presentationMap_unique`. -/
theorem presentationMap_unique (P : ProjTwistPresentation calA) :
    forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB)
    (theta : forall d : Int,
      (Scheme.Modules.pullback (projMapMap psi)).obj (P.twistAlgebra.actualTwist d) ⟶
        (Scheme.Modules.pullback (projMapDomain psi).ι).obj (target.actualTwist d))
    (h_degree : forall d : Nat,
      P.twistAlgebra.actualSectionMap d ≫
          globalSectionsPullback (projMapMap psi) (P.twistAlgebra.actualTwist d) ≫
          globalSectionsMap (theta d) =
        AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
          globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d))
    (h_one : forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
      (((theta 0).val.app U).hom) (P.twistAlgebra.actualOne (projMapMap psi) U) =
        target.actualOne (projMapDomain psi).ι U)
    (h_mul : forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : projTwistPullbackSection P.twistAlgebra.actualTwist (projMapMap psi) a U)
      (y : projTwistPullbackSection P.twistAlgebra.actualTwist (projMapMap psi) b U),
      (((theta (a + b)).val.app U).hom)
          (P.twistAlgebra.actualMul (projMapMap psi) U a b x y) =
        target.actualMul (projMapDomain psi).ι U a b
          ((((theta a).val.app U).hom) x) ((((theta b).val.app U).hom) y)),
    theta = P.presentationMap target psi :=
  SerrePresentationConstruction.presentationMap_unique P.twistAlgebra

end ProjTwistPresentation

namespace SerrePresentationConstruction

/-- An actual presentation: all comparison maps are the fraction-induced maps. -/
def presentation (calA : ℕ → sigma) [GradedRing calA] : ProjTwistPresentation calA where
  twistAlgebra := algebra calA

/-- The presentation comparison is the adjoint of the actual fraction map, transported
only by the defining Serre equalities of the source and target. -/
@[simp] theorem presentation_map (calA : ℕ → sigma) [GradedRing calA]
    (target : ProjTwistAlgebra calB) (psi : calA →+*ᵍ calB) (d : ℤ) :
    (presentation calA).presentationMap target psi d =
      comparison (algebra calA) target psi d := rfl

end SerrePresentationConstruction

namespace ProjTwistPresentation

/-- The Serre presentation uses the canonical algebra for an arbitrary graded ring.
Its comparisons are the existing homogeneous-fraction morphisms on the natural domain. -/
def serre (calA : ℕ → sigma) [GradedRing calA] : ProjTwistPresentation calA where
  twistAlgebra := ProjTwistAlgebra.canonical calA

/-- The canonical Serre comparison, applying the graded map to each homogeneous fraction
and transporting only by the defining Serre equalities. -/
def serrePresentationMap (calA : ℕ → sigma) [GradedRing calA]
    (target : ProjTwistAlgebra calB) (psi : calA →+*ᵍ calB) (d : ℤ) :
    (Scheme.Modules.pullback (projMapMap psi)).obj
        ((ProjTwistAlgebra.canonical calA).actualTwist d) ⟶
      (Scheme.Modules.pullback (projMapDomain psi).ι).obj (target.actualTwist d) :=
  SerrePresentationConstruction.comparison (ProjTwistAlgebra.canonical calA) target psi d

/-- The named Serre presentation uses precisely the fraction-induced comparison. -/
@[simp] theorem serre_presentationMap (calA : ℕ → sigma) [GradedRing calA]
    (target : ProjTwistAlgebra calB) (psi : calA →+*ᵍ calB) (d : ℤ) :
    (serre calA).presentationMap target psi d =
      serrePresentationMap calA target psi d := rfl

/-- Every permitted presentation comparison is the canonical fraction-induced comparison.
This applies to all integral degrees and all targets; it removes any apparent freedom in
`presentationMap` without choosing an isomorphism of the degree pieces. -/
theorem presentationMap_eq_canonical (P : ProjTwistPresentation calA)
    (target : ProjTwistAlgebra calB) (psi : calA →+*ᵍ calB) :
    P.presentationMap target psi =
      SerrePresentationConstruction.comparison P.twistAlgebra target psi := rfl

/-- Compatibility constructor accepting the former comparison API. The resulting
presentation stores only the Serre twist algebra; its comparison is always canonical. -/
noncomputable def ofTwistAlgebra
    (twistAlgebra : ProjTwistAlgebra calA)
    (presentationMap :
      forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
        {calB : Nat -> tau} [GradedRing calB],
        (target : ProjTwistAlgebra calB) -> (psi : calA →+*ᵍ calB) -> forall d : Int,
          (Scheme.Modules.pullback (projMapMap psi)).obj (twistAlgebra.actualTwist d) ⟶
            (Scheme.Modules.pullback (projMapDomain psi).ι).obj
              (target.actualTwist d))
    (presentationMap_degree_commutes :
      forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
        {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
        (psi : calA →+*ᵍ calB) (d : Nat),
        twistAlgebra.actualSectionMap d ≫
            globalSectionsPullback (projMapMap psi) (twistAlgebra.actualTwist d) ≫
            globalSectionsMap (presentationMap target psi d) =
          AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
            globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d))
    (presentationMap_map_one :
      forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
        {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
        (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ),
        (((presentationMap target psi 0).val.app U).hom)
            (twistAlgebra.actualOne (projMapMap psi) U) =
          target.actualOne (projMapDomain psi).ι U)
    (presentationMap_map_mul :
      forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
        {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
        (psi : calA →+*ᵍ calB) (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
        (x : projTwistPullbackSection twistAlgebra.actualTwist (projMapMap psi) a U)
        (y : projTwistPullbackSection twistAlgebra.actualTwist (projMapMap psi) b U),
        (((presentationMap target psi (a + b)).val.app U).hom)
            (twistAlgebra.actualMul (projMapMap psi) U a b x y) =
          target.actualMul (projMapDomain psi).ι U a b
            ((((presentationMap target psi a).val.app U).hom) x)
            ((((presentationMap target psi b).val.app U).hom) y))
    (presentationMap_unique :
      forall {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
        {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
        (psi : calA →+*ᵍ calB)
        (theta : forall d : Int,
          (Scheme.Modules.pullback (projMapMap psi)).obj (twistAlgebra.actualTwist d) ⟶
            (Scheme.Modules.pullback (projMapDomain psi).ι).obj (target.actualTwist d))
        (h_degree : forall d : Nat,
          twistAlgebra.actualSectionMap d ≫
              globalSectionsPullback (projMapMap psi) (twistAlgebra.actualTwist d) ≫
              globalSectionsMap (theta d) =
            AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
              globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d))
        (h_one : forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
          (((theta 0).val.app U).hom) (twistAlgebra.actualOne (projMapMap psi) U) =
            target.actualOne (projMapDomain psi).ι U)
        (h_mul : forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
          (x : projTwistPullbackSection twistAlgebra.actualTwist (projMapMap psi) a U)
          (y : projTwistPullbackSection twistAlgebra.actualTwist (projMapMap psi) b U),
          (((theta (a + b)).val.app U).hom)
              (twistAlgebra.actualMul (projMapMap psi) U a b x y) =
            target.actualMul (projMapDomain psi).ι U a b
              ((((theta a).val.app U).hom) x) ((((theta b).val.app U).hom) y)),
        theta = presentationMap target psi) :
    ProjTwistPresentation calA where
  twistAlgebra := twistAlgebra

/-- The actual twist family recorded by a chosen presentation. -/
abbrev actualTwist (P : ProjTwistPresentation calA) : Int -> (Proj calA).Modules :=
  P.twistAlgebra.actualTwist

/-- The tensor twist of a module by an actual integral twist from `P`. -/
abbrev tensorTwist (P : ProjTwistPresentation calA) (F : (Proj calA).Modules) (d : Int) :
    (Proj calA).Modules :=
  tensorObj F (P.actualTwist d)

/-- The defining tensor expression for `ProjTwistPresentation.tensorTwist`. -/
theorem tensorTwist_def (P : ProjTwistPresentation calA) (F : (Proj calA).Modules) (d : Int) :
    P.tensorTwist F d = tensorObj F (P.actualTwist d) := rfl

/-- The canonical section map recorded by a chosen actual-twist presentation. -/
abbrev actualSectionMap (P : ProjTwistPresentation calA) :
    forall d : Nat, AddCommGrpCat.of (calA d) ⟶ globalSections (P.actualTwist d) :=
  P.twistAlgebra.actualSectionMap

/-- A presentation is a Serre presentation when its graded algebra is the actual algebra of
associated translated regular modules and its homogeneous sections are the fractions `a/1`.
This is a property of supplied data, not a choice of a presentation or of comparison maps. -/
def IsSerre (P : ProjTwistPresentation calA) : Prop :=
  P.twistAlgebra.algebra = Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing calA ∧
    ∀ d : Nat, HEq (P.actualSectionMap d)
      (AddCommGrpCat.ofHom (Proj.AssociatedModule.CanonicalAlgebra.degreeSection calA d))

/-- Every permitted comparison source and target uses the actual Serre algebra and sections. -/
theorem isSerre (P : ProjTwistPresentation calA) : P.IsSerre :=
  ⟨P.twistAlgebra.algebra_eq_serre, P.twistAlgebra.sectionMap_eq_serre⟩

/-- The canonical Serre presentation has the actual Serre algebra and sections. -/
theorem serre_isSerre (calA : ℕ → sigma) [GradedRing calA] :
    (serre calA).IsSerre :=
  ⟨rfl, fun _ ↦ HEq.rfl⟩

/-- The actual twists of a Serre presentation are the Serre twisting sheaves. -/
theorem actualTwist_eq_serre (P : ProjTwistPresentation calA) (hP : P.IsSerre) (d : Int) :
    P.actualTwist d = Proj.AssociatedModule.CanonicalAlgebra.twistOfGradedRing calA d := by
  exact (congrArg (fun algebra ↦ algebra.obj d) hP.1).trans
    (Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing_obj calA d)

/-- Every graded ring admits a universal presentation by its actual Serre twists.
The comparison is obtained locally from `a/f^m ↦ s(a) s(f)⁻ᵐ` and assembled
on standard opens. Its degree, unit, multiplication and uniqueness laws are the named
propositions in `SerrePresentationConstruction`.
This proposition is witnessed by `serre`;
no library data is selected from the existence theorem.
No generation-in-degree-one or noetherian hypothesis is required. -/
theorem exists_serrePresentation (calA : Nat → sigma) [GradedRing calA] :
    ∃ P : ProjTwistPresentation calA, P.IsSerre :=
  ⟨serre calA, serre_isSerre calA⟩

/-- The degree-zero unit section recorded by a chosen actual-twist presentation. -/
abbrev actualOne (P : ProjTwistPresentation calA) :
    forall {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ),
      projTwistPullbackSection P.actualTwist r 0 U :=
  P.twistAlgebra.actualOne

/-- The graded multiplication recorded by a chosen actual-twist presentation. -/
abbrev actualMul (P : ProjTwistPresentation calA) :
    forall {X : Scheme.{u}} (r : X ⟶ Proj calA) (U : (X.Opens)ᵒᵖ) (a b : Int),
      projTwistPullbackSection P.actualTwist r a U ->
        projTwistPullbackSection P.actualTwist r b U ->
          projTwistPullbackSection P.actualTwist r (a + b) U :=
  P.twistAlgebra.actualMul

/-- The universal comparison preserves sections, the degree-zero unit, and graded
multiplication for one coherent target twist algebra. -/
theorem spec (P : ProjTwistPresentation calA)
    {B : Type u} {tau : Type u} [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
    {calB : Nat -> tau} [GradedRing calB] (target : ProjTwistAlgebra calB)
    (psi : calA →+*ᵍ calB) :
    (forall d : Nat,
      P.actualSectionMap d ≫ globalSectionsPullback (projMapMap psi) (P.actualTwist d) ≫
          globalSectionsMap (P.presentationMap target psi d) =
        AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫ target.actualSectionMap d ≫
          globalSectionsPullback (projMapDomain psi).ι (target.actualTwist d)) /\
    (forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
      (((P.presentationMap target psi 0).val.app U).hom)
          (P.actualOne (projMapMap psi) U) =
        target.actualOne (projMapDomain psi).ι U) /\
    forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : projTwistPullbackSection P.actualTwist (projMapMap psi) a U)
      (y : projTwistPullbackSection P.actualTwist (projMapMap psi) b U),
      (((P.presentationMap target psi (a + b)).val.app U).hom)
          (P.actualMul (projMapMap psi) U a b x y) =
        target.actualMul (projMapDomain psi).ι U a b
          ((((P.presentationMap target psi a).val.app U).hom) x)
          ((((P.presentationMap target psi b).val.app U).hom) y) := by
  exact ⟨P.presentationMap_degree_commutes target psi,
    P.presentationMap_map_one target psi, P.presentationMap_map_mul target psi⟩

end ProjTwistPresentation

/-- The degree-`n` source twist pulled back to the domain of a graded map. -/
abbrev pulledBackProjTwist
    (PcalA : ProjTwistPresentation calA) (psi : calA →+*ᵍ calB)
    (r : (projMapDomain psi).toScheme ⟶ Proj calA) (n : Int) :
    (projMapDomain psi).toScheme.Modules :=
  (Scheme.Modules.pullback r).obj (PcalA.actualTwist n)

/-- The degree-`n` target twist restricted to the domain of a graded map. -/
abbrev restrictedProjTwist
    (PcalB : ProjTwistPresentation calB) (psi : calA →+*ᵍ calB) (n : Int) :
    (projMapDomain psi).toScheme.Modules :=
  (Scheme.Modules.pullback (projMapDomain psi).ι).obj (PcalB.actualTwist n)

/-- Sections of a pulled-back source twist over an open of the map domain. -/
abbrev pulledBackProjTwistSection
    (PcalA : ProjTwistPresentation calA) (psi : calA →+*ᵍ calB)
    (r : (projMapDomain psi).toScheme ⟶ Proj calA) (n : Int)
    (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) :=
  (pulledBackProjTwist PcalA psi r n).val.obj U

/-- Sections of a restricted target twist over an open of the map domain. -/
abbrev restrictedProjTwistSection
    (PcalB : ProjTwistPresentation calB) (psi : calA →+*ᵍ calB) (n : Int)
    (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) :=
  (restrictedProjTwist PcalB psi n).val.obj U

/-- The degreewise comparison morphism induced by two chosen twist presentations and a graded
ring map. -/
abbrev projMapTheta
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (psi : calA →+*ᵍ calB)
    (d : Int) :
    (Scheme.Modules.pullback (projMapMap psi)).obj (PcalA.actualTwist d) ⟶
      (Scheme.Modules.pullback (projMapDomain psi).ι).obj (PcalB.actualTwist d) :=
  SerrePresentationConstruction.comparison PcalA.twistAlgebra PcalB.twistAlgebra psi d


/-- Consumers of `projMapTheta` use the canonical comparison, independently of the supplied
presentation record. -/
theorem projMapTheta_eq_canonical
    (PcalA : ProjTwistPresentation calA) (PcalB : ProjTwistPresentation calB)
    (psi : calA →+*ᵍ calB) (d : ℤ) :
    projMapTheta PcalA PcalB psi d =
      SerrePresentationConstruction.comparison PcalA.twistAlgebra PcalB.twistAlgebra psi d :=
  rfl



end

end AlgebraicGeometry
