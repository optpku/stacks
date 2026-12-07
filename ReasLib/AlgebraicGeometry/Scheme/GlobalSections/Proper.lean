module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.Topology.Connected.TotallyDisconnected
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections

/-!
# Global sections of proper schemes over fields

This module records finiteness, factorization, and geometric properties of the
global-sections algebra of a proper scheme over a field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

open Scheme.Hom

section

variable {k : Type u} [Field k]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))

private theorem globalSections_factorization :
    X.toSpecΓ ≫ globalSectionsSpecMap f = f := by
  exact (ΓSpec.adjunction.homEquiv X (.op (CommRingCat.of k))).apply_symm_apply f

private theorem globalSectionsMap_specMap :
    globalSectionsMap (globalSectionsSpecMap f) =
      (Scheme.ΓSpecIso (Scheme.globalSectionsRing X)).inv.hom.comp (globalSectionsMap f) := by
  exact congrArg (fun g : CommRingCat.of k ⟶ Γ(Spec (Scheme.globalSectionsRing X), ⊤) ↦ g.hom)
    (Scheme.SpecΓIdentity.inv.naturality (CommRingCat.ofHom (globalSectionsMap f))).symm

/-- The global-sections algebra of a proper scheme over a field is finite-dimensional. -/
instance globalSectionsFiniteDimensional [IsProper f] :
    FiniteDimensional k (globalSectionsAlg f) := sorry

/-- The ring of global sections of a proper scheme over a field is Artinian. -/
instance globalSectionsIsArtinianRing [IsProper f] :
    IsArtinianRing (globalSectionsAlg f) :=
  IsArtinianRing.of_finite k (globalSectionsAlg f)

/-- The global-sections algebra of a proper scheme over a field is a finite product of local
Artinian algebras indexed by the connected components of the scheme. -/
theorem globalSectionsLocalArtinianFactorization [IsProper f] :
    ∃ (_ : Fintype (ConnectedComponents X.carrier))
      (A : ConnectedComponents X.carrier → Type u)
      (_ : ∀ i, CommRing (A i))
      (_ : ∀ i, Algebra k (A i))
      (_ : ∀ i, IsLocalRing (A i))
      (_ : globalSectionsAlg f ≃ₐ[k] ∀ i, A i),
      ∀ i, IsArtinianRing (A i) := sorry

/-- If a proper scheme over a field is reduced, then its global-sections algebra is a finite
product of finite field extensions indexed by the connected components of the scheme. -/
theorem globalSectionsFieldFactorizationOfIsReduced [IsProper f] [IsReduced X] :
    ∃ (_ : Fintype (ConnectedComponents X.carrier))
      (K : ConnectedComponents X.carrier → Type u)
      (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i))
      (_ : globalSectionsAlg f ≃ₐ[k] ∀ i, K i),
      ∀ i, FiniteDimensional k (K i) := by
  classical
  obtain ⟨hfin, A, hRing, hAlg, hLocal, e, hArt⟩ :=
    globalSectionsLocalArtinianFactorization f
  letI := hfin
  letI := hRing
  letI := hAlg
  letI := hLocal
  letI := hArt
  letI : _root_.IsReduced (globalSectionsAlg f) :=
    inferInstanceAs (_root_.IsReduced Γ(X, ⊤))
  haveI : _root_.IsReduced (∀ i, A i) :=
    isReduced_of_injective e.symm.toRingEquiv e.symm.injective
  have hred (i) : _root_.IsReduced (A i) := by
    constructor
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hnil : IsNilpotent (Pi.single i x : ∀ j, A j) := by
      refine ⟨n + 1, ?_⟩
      ext j
      by_cases hji : j = i
      · subst j
        simpa [pow_succ, hn]
      · simp [Pi.single_eq_of_ne hji]
    simpa using congrFun hnil.eq_zero i
  have hfield (i) : IsField (A i) := by
    letI := hred i
    exact IsArtinianRing.isField_of_isReduced_of_isLocalRing (A i)
  let hField (i) : Field (A i) := (hfield i).toField
  refine ⟨hfin, A, hField, hAlg, e, ?_⟩
  intro i
  exact Module.Finite.of_surjective
    ((Pi.evalAlgHom k A i).comp e.toAlgHom).toLinearMap
    ((Function.surjective_eval i).comp e.surjective)

/-- The global-sections ring of a reduced, connected proper scheme over a field is a field. -/
theorem globalSectionsIsField [IsProper f] [IsReduced X] [ConnectedSpace X] :
    IsField (Scheme.globalSectionsRing X) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsArtinianRing (Scheme.globalSectionsRing X) := globalSectionsIsArtinianRing f
  letI : DiscreteTopology (Spec (Scheme.globalSectionsRing X)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum (Scheme.globalSectionsRing X)))
  letI : PreconnectedSpace (Spec (Scheme.globalSectionsRing X)) :=
    X.toSpecΓ.denseRange.preconnectedSpace X.toSpecΓ.continuous
  letI : Nonempty (Spec (Scheme.globalSectionsRing X)) := Nonempty.map X.toSpecΓ inferInstance
  letI : Subsingleton (Spec (Scheme.globalSectionsRing X)) :=
    subsingleton_of_preconnected_totallyDisconnected
  letI : IrreducibleSpace (Spec (Scheme.globalSectionsRing X)) := ⟨inferInstance⟩
  letI : IsIntegral (Spec (Scheme.globalSectionsRing X)) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  letI : IsDomain (Scheme.globalSectionsRing X) := (affine_isIntegral_iff _).mp inferInstance
  exact IsArtinianRing.isField_of_isDomain _

/-- The affine global-sections morphism of a geometrically reduced proper scheme over a field is
geometrically reduced. -/
instance globalSectionsGeometricallyReduced [IsProper f] [GeometricallyReduced f] :
    GeometricallyReduced (globalSectionsSpecMap f) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsSchemeTheoreticallyDominant X.toSpecΓ := ⟨Scheme.ker_toSpecΓ X⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  let p := pullback.fst (globalSectionsSpecMap f) y
  let q := pullback.snd X.toSpecΓ p
  have h := (IsPullback.of_hasPullback X.toSpecΓ p).paste_vert
    (IsPullback.of_hasPullback (globalSectionsSpecMap f) y)
  rw [globalSections_factorization f] at h
  letI : IsReduced (pullback X.toSpecΓ p) :=
    GeometricallyReduced.geometrically_isReduced y _ _ h
  exact IsSchemeTheoreticallyDominant.isReduced q

/-- If a proper scheme over a field is geometrically reduced, then its global-sections algebra is
a finite product of finite separable field extensions indexed by the connected components. -/
theorem globalSectionsSeparableFieldFactorizationOfGeometricallyReduced
    [IsProper f] [GeometricallyReduced f] :
    ∃ (_ : Fintype (ConnectedComponents X.carrier))
      (K : ConnectedComponents X.carrier → Type u)
      (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i))
      (_ : globalSectionsAlg f ≃ₐ[k] ∀ i, K i),
      ∀ i, FiniteDimensional k (K i) ∧ Algebra.IsSeparable k (K i) := by
  classical
  letI : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  obtain ⟨hfin, K, hField, hAlg, e, hdim⟩ := globalSectionsFieldFactorizationOfIsReduced f
  letI := hfin
  letI := hField
  letI := hAlg
  letI := hdim
  refine ⟨hfin, K, hField, hAlg, e, fun i ↦ ⟨hdim i, ?_⟩⟩
  let L := K i
  letI : GeometricallyReduced (Spec.map (ofHom (algebraMap k (globalSectionsAlg f)))) :=
    globalSectionsGeometricallyReduced f
  have H := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k L (globalSectionsAlg f))).flip
  letI : IsReduced (Spec (CommRingCat.of (L ⊗[k] globalSectionsAlg f))) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ H
  letI : _root_.IsReduced (L ⊗[k] globalSectionsAlg f) :=
    (affine_isReduced_iff (CommRingCat.of (L ⊗[k] globalSectionsAlg f))).mp inferInstance
  let E : (L ⊗[k] globalSectionsAlg f) ≃ₐ[k] ∀ j, L ⊗[k] K j :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[k] L) e).trans
      ((Algebra.TensorProduct.piRight k L L K).restrictScalars k)
  haveI : _root_.IsReduced (∀ j, L ⊗[k] K j) :=
    isReduced_of_injective E.symm.toRingEquiv E.symm.injective
  letI : _root_.IsReduced (L ⊗[k] L) := by
    constructor
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hnil : IsNilpotent (Pi.single i x : ∀ j, L ⊗[k] K j) := by
      refine ⟨n + 1, ?_⟩
      ext j
      by_cases hji : j = i
      · subst j
        simpa [pow_succ, hn]
      · simp [Pi.single_eq_of_ne hji]
    simpa using congrFun hnil.eq_zero i
  letI : IsArtinianRing (L ⊗[k] L) := IsArtinianRing.of_finite L _
  letI : IsSemisimpleRing (L ⊗[k] L) := IsArtinianRing.isSemisimpleRing_of_isReduced _
  have hidem : IsIdempotentElem (KaehlerDifferential.ideal k L) := by
    obtain ⟨a, ha, heq⟩ :=
      IsSemisimpleRing.ideal_eq_span_idempotent (KaehlerDifferential.ideal k L)
    rw [heq]
    simpa [IsIdempotentElem, Ideal.span_singleton_mul_span_singleton] using
      congrArg (fun x : L ⊗[k] L ↦ Ideal.span {x}) ha.eq
  letI : Algebra.FormallyUnramified k L :=
    ⟨(Ideal.cotangent_subsingleton_iff _).mpr hidem⟩
  exact Algebra.FormallyUnramified.isSeparable k L

/-- The global-sections algebra of a connected geometrically reduced proper scheme over a field
is separable. -/
instance globalSectionsIsSeparable
    [IsProper f] [ConnectedSpace X] [GeometricallyReduced f] :
    Algebra.IsSeparable k (globalSectionsAlg f) := by
  classical
  obtain ⟨_, K, hK, hAlg, e, hsep⟩ :=
    globalSectionsSeparableFieldFactorizationOfGeometricallyReduced f
  letI := hK
  letI := hAlg
  obtain ⟨i⟩ := (inferInstance : Nonempty (ConnectedComponents X.carrier))
  letI : Unique (ConnectedComponents X.carrier) := uniqueOfSubsingleton i
  let e' : globalSectionsAlg f ≃ₐ[k] K default :=
    e.trans (.ofRingEquiv (f := RingEquiv.piUnique K) (by intro x; rfl))
  refine ⟨fun x ↦ ?_⟩
  have hx := (hsep default).2.isSeparable' (e' x)
  change Polynomial.Separable (minpoly k x)
  change Polynomial.Separable (minpoly k (e' x)) at hx
  rwa [minpoly.algEquiv_eq e' x] at hx

/-- The affine global-sections morphism of a geometrically connected proper scheme over a field
is geometrically irreducible. -/
instance globalSectionsGeometricallyIrreducibleOfGeometricallyConnected
    [IsProper f] [GeometricallyConnected f] :
    GeometricallyIrreducible (globalSectionsSpecMap f) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsSchemeTheoreticallyDominant X.toSpecΓ := ⟨Scheme.ker_toSpecΓ X⟩
  letI : IsFinite (globalSectionsSpecMap f) := by
    rw [globalSectionsSpecMap, IsFinite.SpecMap_iff]
    change (algebraMap k (globalSectionsAlg f)).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  let A := pullback (globalSectionsSpecMap f) y
  let p := pullback.fst (globalSectionsSpecMap f) y
  let q := pullback.snd X.toSpecΓ p
  have h := (IsPullback.of_hasPullback X.toSpecΓ p).paste_vert
    (IsPullback.of_hasPullback (globalSectionsSpecMap f) y)
  rw [globalSections_factorization f] at h
  letI : ConnectedSpace ↥(pullback X.toSpecΓ p) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ h
  letI : PreconnectedSpace A := q.denseRange.preconnectedSpace q.continuous
  letI : Nonempty A := Nonempty.map q inferInstance
  letI : Algebra Γ(Spec (CommRingCat.of K), ⊤) Γ(A, ⊤) :=
    (pullback.snd (globalSectionsSpecMap f) y).appTop.hom.toAlgebra
  letI : Module.Finite Γ(Spec (CommRingCat.of K), ⊤) Γ(A, ⊤) :=
    (pullback.snd (globalSectionsSpecMap f) y).finite_appTop
  letI : IsArtinianRing Γ(A, ⊤) :=
    IsArtinianRing.of_finite Γ(Spec (CommRingCat.of K), ⊤) Γ(A, ⊤)
  letI : IsLocallyArtinian A := IsLocallyArtinian.of_isImmersion A.isoSpec.hom
  letI : Subsingleton A := subsingleton_of_preconnected_totallyDisconnected
  exact ⟨inferInstance⟩

/-- The affine global-sections morphism of a geometrically irreducible proper scheme over a field
is geometrically irreducible. -/
instance globalSectionsGeometricallyIrreducibleOfGeometricallyIrreducible
    [IsProper f] [GeometricallyIrreducible f] :
    GeometricallyIrreducible (globalSectionsSpecMap f) := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsSchemeTheoreticallyDominant X.toSpecΓ := ⟨Scheme.ker_toSpecΓ X⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  let p := pullback.fst (globalSectionsSpecMap f) y
  let q := pullback.snd X.toSpecΓ p
  have h := (IsPullback.of_hasPullback X.toSpecΓ p).paste_vert
    (IsPullback.of_hasPullback (globalSectionsSpecMap f) y)
  rw [globalSections_factorization f] at h
  letI : IrreducibleSpace ↥(pullback X.toSpecΓ p) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace y _ _ h
  rw [irreducibleSpace_def]
  simpa only [Set.top_eq_univ, Set.image_univ, q.denseRange.closure_eq] using
    ((IrreducibleSpace.isIrreducible_univ _).image q q.continuous.continuousOn).closure

private theorem purelyInseparable_of_finite_geometricallyIrreducible
    {E : Type u} [Field E] [Algebra k E] [FiniteDimensional k E]
    [GeometricallyIrreducible (Spec.map (ofHom (algebraMap k E)))] :
    IsPurelyInseparable k E := by
  let Ω := AlgebraicClosure E
  let T := Ω ⊗[k] E
  have H := (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct k Ω E)).flip
  letI : IrreducibleSpace (Spec (CommRingCat.of T)) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ H
  letI : IrreducibleSpace (PrimeSpectrum T) :=
    inferInstanceAs (IrreducibleSpace (Spec (CommRingCat.of T)))
  letI : IsArtinianRing T := IsArtinianRing.of_finite Ω T
  letI : Subsingleton (PrimeSpectrum T) := subsingleton_of_preconnected_totallyDisconnected
  rw [isPurelyInseparable_iff_subsingleton_emb]
  refine ⟨fun φ ψ ↦ ?_⟩
  let Φ : T →ₐ[k] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id k Ω) φ (fun _ _ ↦ Commute.all _ _)
  let Ψ : T →ₐ[k] Ω :=
    Algebra.TensorProduct.lift (AlgHom.id k Ω) ψ (fun _ _ ↦ Commute.all _ _)
  have evalΦ (a : Ω) (b : E) : Φ (a ⊗ₜ[k] b) = a * φ b :=
    Algebra.TensorProduct.lift_tmul (AlgHom.id k Ω) φ (fun _ _ ↦ Commute.all _ _) a b
  have evalΨ (a : Ω) (b : E) : Ψ (a ⊗ₜ[k] b) = a * ψ b :=
    Algebra.TensorProduct.lift_tmul (AlgHom.id k Ω) ψ (fun _ _ ↦ Commute.all _ _) a b
  let pΦ : PrimeSpectrum T := ⟨RingHom.ker Φ.toRingHom, RingHom.ker_isPrime Φ.toRingHom⟩
  let pΨ : PrimeSpectrum T := ⟨RingHom.ker Ψ.toRingHom, RingHom.ker_isPrime Ψ.toRingHom⟩
  have hker : RingHom.ker Φ.toRingHom = RingHom.ker Ψ.toRingHom :=
    congrArg PrimeSpectrum.asIdeal (Subsingleton.elim pΦ pΨ)
  ext x
  have hΦ : (1 ⊗ₜ[k] x - φ x ⊗ₜ[k] (1 : E) : T) ∈ RingHom.ker Φ.toRingHom := by
    change Φ (1 ⊗ₜ[k] x - φ x ⊗ₜ[k] (1 : E)) = 0
    rw [map_sub, evalΦ, evalΦ]
    simp
  have hΨ : (1 ⊗ₜ[k] x - φ x ⊗ₜ[k] (1 : E) : T) ∈ RingHom.ker Ψ.toRingHom :=
    hker ▸ hΦ
  have hsub : ψ x - φ x = 0 := by
    change Ψ (1 ⊗ₜ[k] x - φ x ⊗ₜ[k] (1 : E)) = 0 at hΨ
    rw [map_sub, evalΨ, evalΨ] at hΨ
    simpa using hΨ
  exact (sub_eq_zero.mp hsub).symm

/-- The global-sections algebra of a reduced geometrically irreducible proper scheme over a field
is purely inseparable. -/
instance globalSectionsIsPurelyInseparable
    [IsProper f] [IsReduced X] [GeometricallyIrreducible f] :
    IsPurelyInseparable k (globalSectionsAlg f) := by
  letI : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  exact @purelyInseparable_of_finite_geometricallyIrreducible k _ (globalSectionsAlg f)
    (globalSectionsIsField f).toField (globalSectionsAlgebra f)
    (globalSectionsFiniteDimensional f)
    (globalSectionsGeometricallyIrreducibleOfGeometricallyIrreducible f)

/-- For a geometrically reduced and geometrically connected proper scheme over a field, the
canonical map from the field to the ring of global sections is bijective. -/
theorem Scheme.GlobalSections.map_bijective_of_geometricallyReduced_geometricallyConnected
    [IsProper f] [GeometricallyReduced f] [GeometricallyConnected f] :
    Function.Bijective (globalSectionsMap f) := by
  letI : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton f
  letI : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f
  letI : IsFinite (globalSectionsSpecMap f) := by
    rw [globalSectionsSpecMap, IsFinite.SpecMap_iff]
    change (algebraMap k (globalSectionsAlg f)).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  let e : globalSectionsAlg f ≃ₐ[k] globalSectionsAlg (globalSectionsSpecMap f) :=
    .ofRingEquiv (f := (Scheme.ΓSpecIso (Scheme.globalSectionsRing X)).symm.commRingCatIsoToRingEquiv)
      (fun x ↦ congrArg (fun g ↦ g x) (globalSectionsMap_specMap f).symm)
  letI : IsPurelyInseparable k (globalSectionsAlg (globalSectionsSpecMap f)) :=
    globalSectionsIsPurelyInseparable (globalSectionsSpecMap f)
  letI : IsPurelyInseparable k (globalSectionsAlg f) :=
    e.isPurelyInseparable_iff.mpr inferInstance
  letI : Nontrivial (globalSectionsAlg f) := (globalSectionsIsField f).nontrivial
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable k (globalSectionsAlg f)

/-- For a geometrically integral proper scheme over a field, the canonical map from the field to
the ring of global sections is bijective. -/
theorem globalSectionsAlgebraMapBijectiveOfGeometricallyIntegral
    [IsProper f] [GeometricallyIntegral f] :
    Function.Bijective (globalSectionsMap f) := by
  letI : GeometricallyConnected f := ⟨by
    intro K _ y Z fst snd h
    haveI : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd h
    infer_instance⟩
  exact Scheme.GlobalSections.map_bijective_of_geometricallyReduced_geometricallyConnected f

/-- For a proper scheme over a field, the canonical morphism to the spectrum of its global
sections is geometrically connected. -/
theorem geometricallyConnected_toSpecΓ_of_isProper [IsProper f] :
    geometrically (ConnectedSpace ·) X.toSpecΓ := sorry

namespace Scheme.GlobalSections

/-- For a geometrically reduced proper scheme over a field, the canonical map from the field to
the ring of global sections is bijective exactly when the scheme is geometrically connected. -/
theorem map_bijective_iff_geometricallyConnected_of_geometricallyReduced
    [IsProper f] [GeometricallyReduced f] :
    Function.Bijective (globalSectionsMap f) ↔ GeometricallyConnected f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ map_bijective_of_geometricallyReduced_geometricallyConnected f⟩
  haveI : IsIso (CommRingCat.ofHom (globalSectionsMap f)) :=
    (RingEquiv.ofBijective (globalSectionsMap f) h).toCommRingCatIso.isIso_hom
  haveI : IsIso (globalSectionsSpecMap f) := by
    dsimp only [globalSectionsSpecMap]
    infer_instance
  refine ⟨?_⟩
  have hc : geometrically (ConnectedSpace ·) (X.toSpecΓ ≫ globalSectionsSpecMap f) :=
    MorphismProperty.RespectsIso.postcomp (geometrically (ConnectedSpace ·))
      (globalSectionsSpecMap f) X.toSpecΓ (geometricallyConnected_toSpecΓ_of_isProper f)
  simpa only [globalSections_factorization f] using hc

end Scheme.GlobalSections

end

end AlgebraicGeometry
