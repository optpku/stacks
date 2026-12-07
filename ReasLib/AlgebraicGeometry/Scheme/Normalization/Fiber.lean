module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Reduction
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.Affine
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.FiniteComponents.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.RingTheory.Normalization.BaseChange.Flat

/-!
# Normalization fibers and stalks

The normalization and its fibers are unchanged by scheme reduction. The comparison maps
are induced by the relative-normalization universal property and the residue-field maps.

For a locally Noetherian scheme, a reduced stalk identifies the normalization fiber
with the spectrum of the closed fiber of the normalization of that local ring.
The construction uses affine normalization charts, localization of integral closure,
and the reduction comparison; both directions respect the normalization and residue-field
projections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct
universe u
namespace AlgebraicGeometry.Scheme.Normalization

/-- The isomorphism on residue-field spectra induced by the reduction inclusion. -/
noncomputable def normalizationReductionResidueFieldSpecIso (X : Scheme.{u})
    (x : X.reduction) :
    Spec (X.reduction.residueField x) ≅ Spec (X.residueField (X.reductionι x)) := by
  letI := reductionResidueFieldMapIsIso X x
  exact asIso (Spec.map (X.reductionι.residueFieldMap x))

variable (X : Scheme.{u}) [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Passing to the reduction does not change the normalization fiber, compatibly
with the residue-field identification. -/
noncomputable def normalizationFiberReductionIso (x : X.reduction) :
    X.normalizationTo.fiber (X.reductionι x) ≅ X.reduction.normalizationTo.fiber x := by
  let e := normalizationReductionIso X
  let a := normalizationReductionResidueFieldSpecIso X x
  have he : e.hom ≫ X.reduction.normalizationTo ≫ X.reductionι = X.normalizationTo := by
    rw [← Category.assoc, normalizationReductionIso_hom_comp, normalizationToReduction_comp]
  have hae : a.hom ≫ X.fromSpecResidueField (X.reductionι x) =
      X.reduction.fromSpecResidueField x ≫ X.reductionι :=
    X.reductionι.SpecMap_residueFieldMap_fromSpecResidueField x
  let h : X.normalizationTo.fiber (X.reductionι x) ⟶
      X.reduction.normalizationTo.fiber x :=
    pullback.lift (X.normalizationTo.fiberι _ ≫ e.hom)
      (X.normalizationTo.fiberToSpecResidueField _ ≫ a.inv) (by
        apply (cancel_mono X.reductionι).mp
        simp only [Category.assoc]
        rw [he, ← hae, a.inv_hom_id_assoc]
        exact X.normalizationTo.fiber_fac _)
  let k : X.reduction.normalizationTo.fiber x ⟶
      X.normalizationTo.fiber (X.reductionι x) :=
    pullback.lift (X.reduction.normalizationTo.fiberι _ ≫ e.inv)
      (X.reduction.normalizationTo.fiberToSpecResidueField _ ≫ a.hom) (by
        rw [Category.assoc, ← he, e.inv_hom_id_assoc, Category.assoc, hae]
        simpa only [Category.assoc] using
          congrArg (fun z ↦ z ≫ X.reductionι) (X.reduction.normalizationTo.fiber_fac x))
  refine ⟨h, k, ?_, ?_⟩
  · apply pullback.hom_ext <;> simp [h, k, Category.assoc,
      Hom.fiberι, Hom.fiberToSpecResidueField]
  · apply pullback.hom_ext <;> simp [h, k, Category.assoc,
      Hom.fiberι, Hom.fiberToSpecResidueField]

set_option backward.isDefEq.respectTransparency false in
/-- The forward fiber comparison is induced by the normalization comparison. -/
@[reassoc (attr := simp)]
theorem normalizationFiberReductionIso_hom_fiberι (x : X.reduction) :
    (normalizationFiberReductionIso X x).hom ≫ X.reduction.normalizationTo.fiberι x =
      X.normalizationTo.fiberι (X.reductionι x) ≫ (normalizationReductionIso X).hom := by
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison uses the inverse residue-field identification on the base. -/
@[reassoc (attr := simp)]
theorem normalizationFiberReductionIso_hom_residueField (x : X.reduction) :
    (normalizationFiberReductionIso X x).hom ≫
        X.reduction.normalizationTo.fiberToSpecResidueField x =
      X.normalizationTo.fiberToSpecResidueField (X.reductionι x) ≫
        (normalizationReductionResidueFieldSpecIso X x).inv := by
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The reverse fiber comparison is induced by the inverse normalization comparison. -/
@[reassoc (attr := simp)]
theorem normalizationFiberReductionIso_inv_fiberι (x : X.reduction) :
    (normalizationFiberReductionIso X x).inv ≫ X.normalizationTo.fiberι (X.reductionι x) =
      X.reduction.normalizationTo.fiberι x ≫ (normalizationReductionIso X).inv := by
  exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison respects the canonical map on residue-field spectra. -/
@[reassoc (attr := simp)]
theorem normalizationFiberReductionIso_inv_residueField (x : X.reduction) :
    (normalizationFiberReductionIso X x).inv ≫
        X.normalizationTo.fiberToSpecResidueField (X.reductionι x) =
      X.reduction.normalizationTo.fiberToSpecResidueField x ≫
        (normalizationReductionResidueFieldSpecIso X x).hom := by
  exact pullback.lift_snd _ _ _

end AlgebraicGeometry.Scheme.Normalization

namespace AlgebraicGeometry.Scheme.Normalization

section OpenChart

set_option backward.defeqAttrib.useBackward true

set_option backward.isDefEq.respectTransparency false in
/-- Compute a fiber in an open chart containing the whole fiber. -/
noncomputable def fiberIsoPullbackOfOpenChart {Y X A Z : Scheme.{u}}
    (f : Y ⟶ X) (x : X) (i : A ⟶ X) [Mono i]
    (j : Z ⟶ Y) [IsOpenImmersion j] (g : Z ⟶ A)
    (k : Spec (X.residueField x) ⟶ A)
    (hj : j ≫ f = g ≫ i) (hk : k ≫ i = X.fromSpecResidueField x)
    (hrange : Set.range (f.fiberι x) ⊆ Set.range j) :
    f.fiber x ≅ pullback g k := by
  let l := IsOpenImmersion.lift j (f.fiberι x) hrange
  have hl : l ≫ j = f.fiberι x := IsOpenImmersion.lift_fac _ _ _
  let h : f.fiber x ⟶ pullback g k :=
    pullback.lift l (f.fiberToSpecResidueField x) (by
      apply (cancel_mono i).mp
      rw [Category.assoc, ← hj, ← Category.assoc, hl, Category.assoc, hk]
      exact f.fiber_fac x)
  let q : pullback g k ⟶ f.fiber x :=
    pullback.lift (pullback.fst g k ≫ j) (pullback.snd g k) (by
      rw [Category.assoc, hj, ← Category.assoc, pullback.condition, Category.assoc, hk])
  refine ⟨h, q, ?_, ?_⟩
  · apply pullback.hom_ext <;>
      simp only [h, q, Hom.fiberToSpecResidueField, Category.assoc,
        pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        Category.id_comp]
    exact hl
  · apply pullback.hom_ext
    · apply (cancel_mono j).mp
      simp only [h, q, Category.assoc, Hom.fiberι,
        Hom.fiberToSpecResidueField, hl, pullback.lift_fst, Category.id_comp]
    · simp only [h, q, Category.assoc, pullback.lift_snd, Hom.fiberToSpecResidueField,
        Category.id_comp]


variable {Y X A Z : Scheme.{u}} (f : Y ⟶ X) (x : X) (i : A ⟶ X) [Mono i]
    (j : Z ⟶ Y) [IsOpenImmersion j] (g : Z ⟶ A)
    (k : Spec (X.residueField x) ⟶ A)
    (hj : j ≫ f = g ≫ i) (hk : k ≫ i = X.fromSpecResidueField x)
    (hrange : Set.range (f.fiberι x) ⊆ Set.range j)

/-- The chart comparison preserves the residue-field projection. -/
@[reassoc (attr := simp)]
theorem fiberIsoPullbackOfOpenChart_hom_snd :
    (fiberIsoPullbackOfOpenChart f x i j g k hj hk hrange).hom ≫ pullback.snd g k =
      f.fiberToSpecResidueField x := pullback.lift_snd _ _ _

/-- The inverse chart comparison is induced by the chart inclusion. -/
@[reassoc (attr := simp)]
theorem fiberIsoPullbackOfOpenChart_inv_fiberι :
    (fiberIsoPullbackOfOpenChart f x i j g k hj hk hrange).inv ≫ f.fiberι x =
      pullback.fst g k ≫ j := pullback.lift_fst _ _ _

/-- The inverse chart comparison preserves the residue-field projection. -/
@[reassoc (attr := simp)]
theorem fiberIsoPullbackOfOpenChart_inv_residueField :
    (fiberIsoPullbackOfOpenChart f x i j g k hj hk hrange).inv ≫
      f.fiberToSpecResidueField x = pullback.snd g k := pullback.lift_snd _ _ _

end OpenChart

section StalkFiber

set_option backward.defeqAttrib.useBackward true

/-- The residue-field projection of the closed fiber of the normalized stalk. -/
noncomputable def normalizationStalkFiberToResidueField (X : Scheme.{u}) (x : X) :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ⟶
      Spec (X.residueField x) := by
  exact Spec.map (CommRingCat.ofHom
    ((algebraMap (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).ResidueField
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
        (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))).comp
      (_root_.Normalization.BaseChange.localPrimeResidueEquiv
        (X.presheaf.stalk x)).symm.toRingHom))

private theorem specAlgEquivSymm_comp
    {K A B : Type u} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K B)) =
      Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ _ = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro k
  exact e.symm.commutes k

set_option backward.isDefEq.respectTransparency false in
/-- Compute the normalization fiber in an affine neighborhood of a point of a
reduced scheme with finitely many irreducible components on compact opens. -/
noncomputable def normalizationFiberIsoSpecStalkOfAffine
    {X : Scheme.{u}} [IsReduced X]
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ≅
      X.normalizationTo.fiber x := by
  let R : Type u := Γ(X, (U : X.Opens))
  let S : Type u := X.presheaf.stalk x
  let K : Type u := IsLocalRing.ResidueField S
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : IsLocalization.AtPrime S P := U.2.isLocalization_stalk ⟨x, hx⟩
  letI : Module.Flat R S := IsLocalization.flat S P.primeCompl

  let j := GenericPointCoproduct.Affine.TotalQuotient.normalizationChart U
  let g := Spec.map (CommRingCat.ofHom (algebraMap R (_root_.Normalization.normalizationRing R)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hk : k ≫ U.2.fromSpec = X.fromSpecResidueField x := by
    have h := congrArg (fun t ↦ Spec.map (X.residue x) ≫ t)
      (U.2.fromSpecStalk_eq_fromSpecStalk hx)
    change Spec.map (X.presheaf.germ (U : X.Opens) x hx ≫ X.residue x) ≫ U.2.fromSpec = _
    simpa only [IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      Scheme.fromSpecResidueField] using h
  have hrange : Set.range (X.normalizationTo.fiberι x) ⊆ Set.range j := by
    rw [X.normalizationTo.range_fiberι,
      GenericPointCoproduct.Affine.TotalQuotient.normalizationChart_range]
    intro z hz
    change X.normalizationTo z ∈ (U : X.Opens)
    have hz' : X.normalizationTo z = x := hz
    simpa only [hz'] using hx
  let e := fiberIsoPullbackOfOpenChart X.normalizationTo x U.2.fromSpec j g k
    (GenericPointCoproduct.Affine.TotalQuotient.normalizationChart_to U) hk hrange
  letI := _root_.Normalization.BaseChange.localNormalizationFiberAlgebra S
  let eR := _root_.Normalization.BaseChange.localizationNormalizationFiberEquiv
    (S := S) P.primeCompl (affineOpen_sections_finite_minimalPrimes U)
  exact Scheme.Spec.mapIso eR.toRingEquiv.toCommRingCatIso.symm.op ≪≫
    (pullbackSpecIso R K (_root_.Normalization.normalizationRing R)).symm ≪≫
      pullbackSymmetry _ _ ≪≫ e.symm


set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison preserves the canonical residue-field projection. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalkOfAffine_hom_residueField
    {X : Scheme.{u}} [IsReduced X] [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) :
    (normalizationFiberIsoSpecStalkOfAffine U x hx).hom ≫
      X.normalizationTo.fiberToSpecResidueField x = normalizationStalkFiberToResidueField X x := by
  let R : Type u := Γ(X, (U : X.Opens))
  let S : Type u := X.presheaf.stalk x
  let K : Type u := IsLocalRing.ResidueField S
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : IsLocalization.AtPrime S P := U.2.isLocalization_stalk ⟨x, hx⟩
  letI : Module.Flat R S := IsLocalization.flat S P.primeCompl
  letI := _root_.Normalization.BaseChange.localNormalizationFiberAlgebra S
  let eR := _root_.Normalization.BaseChange.localizationNormalizationFiberEquiv
    (S := S) P.primeCompl (affineOpen_sections_finite_minimalPrimes U)
  dsimp only [normalizationFiberIsoSpecStalkOfAffine, normalizationStalkFiberToResidueField]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    fiberIsoPullbackOfOpenChart_inv_residueField,
    pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst']
  exact specAlgEquivSymm_comp eR


/-- Map the closed normalized stalk fiber into the global normalization through an
affine chart, using the canonical normalization map on rings. -/
noncomputable def normalizationStalkFiberChartMap
    {X : Scheme.{u}} [IsReduced X] [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ⟶ X.normalization := by
  let R : Type u := Γ(X, (U : X.Opens))
  let S : Type u := X.presheaf.stalk x
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : IsLocalization.AtPrime S P := U.2.isLocalization_stalk ⟨x, hx⟩
  letI : Module.Flat R S := IsLocalization.flat S P.primeCompl
  let α : _root_.Normalization.normalizationRing R →+*
      (IsLocalRing.maximalIdeal S).Fiber (_root_.Normalization.normalizationRing S) :=
    (Algebra.TensorProduct.includeRight :
      _root_.Normalization.normalizationRing S →ₐ[S]
        (IsLocalRing.maximalIdeal S).Fiber (_root_.Normalization.normalizationRing S)).toRingHom.comp
          (_root_.Normalization.BaseChange.toNormalization (R := R) (S := S)).toRingHom
  exact Spec.map (CommRingCat.ofHom α) ≫
    GenericPointCoproduct.Affine.TotalQuotient.normalizationChart U

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison is induced by the canonical map into the normalization chart. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalkOfAffine_hom_fiberι
    {X : Scheme.{u}} [IsReduced X] [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (U : X.affineOpens) (x : X) (hx : x ∈ (U : X.Opens)) :
    (normalizationFiberIsoSpecStalkOfAffine U x hx).hom ≫ X.normalizationTo.fiberι x =
      normalizationStalkFiberChartMap U x hx := by
  let R : Type u := Γ(X, (U : X.Opens))
  let S : Type u := X.presheaf.stalk x
  let K : Type u := IsLocalRing.ResidueField S
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : (U : X.Opens))
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : IsLocalization.AtPrime S P := U.2.isLocalization_stalk ⟨x, hx⟩
  letI : Module.Flat R S := IsLocalization.flat S P.primeCompl
  letI := _root_.Normalization.BaseChange.localNormalizationFiberAlgebra S
  let eR := _root_.Normalization.BaseChange.localizationNormalizationFiberEquiv
    (S := S) P.primeCompl (affineOpen_sections_finite_minimalPrimes U)
  dsimp only [normalizationFiberIsoSpecStalkOfAffine, normalizationStalkFiberChartMap]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    fiberIsoPullbackOfOpenChart_inv_fiberι, pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  change Spec.map (CommRingCat.ofHom eR.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      _root_.Normalization.normalizationRing R →ₐ[R]
        K ⊗[R] _root_.Normalization.normalizationRing R).toRingHom) ≫ _ = _
  rw [← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro n
  change eR.symm ((1 : K) ⊗ₜ[R] n) =
    (1 : (IsLocalRing.maximalIdeal S).ResidueField) ⊗ₜ[S]
      _root_.Normalization.BaseChange.toNormalization n
  simpa only [map_one] using
    _root_.Normalization.BaseChange.localizationNormalizationFiberEquiv_symm_tmul
      (S := S) P.primeCompl (affineOpen_sections_finite_minimalPrimes U) (1 : K) n

set_option backward.isDefEq.respectTransparency false in
/-- Compute the normalization fiber using an affine chart of the reduction at a
point where the original stalk is reduced. -/
noncomputable def normalizationFiberIsoSpecStalkAtReduction
    (X : Scheme.{u}) [IsLocallyNoetherian X] (y : X.reduction)
    [_root_.IsReduced (X.presheaf.stalk (X.reductionι y))] :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk (X.reductionι y))).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk (X.reductionι y))))) ≅
      X.normalizationTo.fiber (X.reductionι y) := by
  letI : IsIso (X.reductionι.stalkMap y) := reductionStalkMapIsIso X y
  let e := (asIso (X.reductionι.stalkMap y)).commRingCatIsoToRingEquiv
  let eR := _root_.Normalization.BaseChange.normalizationFiberEquivOfRingEquiv e
    (X.stalk_finite_minimalPrimes (X.reductionι y))
  letI : IsReduced X.reduction := reductionIsReduced X
  let U : X.reduction.affineOpens :=
    ⟨(X.reduction.affineCover.f (X.reduction.affineCover.idx y)).opensRange,
      isAffineOpen_opensRange _⟩
  exact Scheme.Spec.mapIso eR.toCommRingCatIso.symm.op ≪≫
    normalizationFiberIsoSpecStalkOfAffine U y (X.reduction.affineCover.covers y) ≪≫
      (normalizationFiberReductionIso X y).symm


set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduction-chart construction preserves the residue-field projection. -/
theorem normalizationFiberIsoSpecStalkAtReduction_hom_residueField
    (X : Scheme.{u}) [IsLocallyNoetherian X] (y : X.reduction)
    [_root_.IsReduced (X.presheaf.stalk (X.reductionι y))] :
    (normalizationFiberIsoSpecStalkAtReduction X y).hom ≫
        X.normalizationTo.fiberToSpecResidueField (X.reductionι y) =
      normalizationStalkFiberToResidueField X (X.reductionι y) := by
  letI : IsIso (X.reductionι.stalkMap y) := reductionStalkMapIsIso X y
  let R : Type u := X.presheaf.stalk (X.reductionι y)
  let S : Type u := X.reduction.presheaf.stalk y
  let e := (asIso (X.reductionι.stalkMap y)).commRingCatIsoToRingEquiv
  let hfinite := X.stalk_finite_minimalPrimes (X.reductionι y)
  let eR := _root_.Normalization.BaseChange.normalizationFiberEquivOfRingEquiv e hfinite
  letI : IsReduced X.reduction := reductionIsReduced X
  letI := _root_.Normalization.BaseChange.localNormalizationFiberAlgebra R
  letI := _root_.Normalization.BaseChange.localNormalizationFiberAlgebra S
  dsimp only [normalizationFiberIsoSpecStalkAtReduction]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    normalizationFiberReductionIso_inv_residueField,
    normalizationFiberIsoSpecStalkOfAffine_hom_residueField_assoc]
  change Spec.map (CommRingCat.ofHom eR.symm.toRingHom) ≫
      normalizationStalkFiberToResidueField X.reduction y ≫
        Spec.map (X.reductionι.residueFieldMap y) = _
  dsimp only [normalizationStalkFiberToResidueField]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro k
  change eR.symm (algebraMap (IsLocalRing.ResidueField S) _
    (IsLocalRing.ResidueField.mapEquiv e k)) = algebraMap (IsLocalRing.ResidueField R) _ k
  rw [← _root_.Normalization.BaseChange.normalizationFiberEquivOfRingEquiv_residue
    e hfinite, eR.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The normalization fiber at a reduced stalk of a locally Noetherian scheme is the
spectrum of the closed fiber of the normalization of that stalk. No global reducedness
assumption is needed (Stacks, tag 0CBT). -/
noncomputable def normalizationFiberIsoSpecStalk (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ≅
      X.normalizationTo.fiber x := by
  let y := (reductionHomeomorph X).symm x
  have hy : X.reductionι y = x := (reductionHomeomorph X).apply_symm_apply x
  letI : _root_.IsReduced (X.presheaf.stalk (X.reductionι y)) := by rw [hy]; infer_instance
  exact hy ▸ normalizationFiberIsoSpecStalkAtReduction X y



/-- The canonical map from the closed normalized stalk fiber into the normalization,
constructed through a chart of the reduction. -/
noncomputable def normalizationStalkFiberToNormalizationAtReduction
    (X : Scheme.{u}) [IsLocallyNoetherian X] (y : X.reduction)
    [_root_.IsReduced (X.presheaf.stalk (X.reductionι y))] :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk (X.reductionι y))).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk (X.reductionι y))))) ⟶
      X.normalization := by
  letI : IsIso (X.reductionι.stalkMap y) := reductionStalkMapIsIso X y
  let e := (asIso (X.reductionι.stalkMap y)).commRingCatIsoToRingEquiv
  let eR := _root_.Normalization.BaseChange.normalizationFiberEquivOfRingEquiv e
    (X.stalk_finite_minimalPrimes (X.reductionι y))
  letI : IsReduced X.reduction := reductionIsReduced X
  let U : X.reduction.affineOpens :=
    ⟨(X.reduction.affineCover.f (X.reduction.affineCover.idx y)).opensRange,
      isAffineOpen_opensRange _⟩
  exact Spec.map (CommRingCat.ofHom eR.symm.toRingHom) ≫
    normalizationStalkFiberChartMap U y (X.reduction.affineCover.covers y) ≫
      (normalizationReductionIso X).inv

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduction-chart comparison induces the canonical map into the normalization. -/
theorem normalizationFiberIsoSpecStalkAtReduction_hom_fiberι
    (X : Scheme.{u}) [IsLocallyNoetherian X] (y : X.reduction)
    [_root_.IsReduced (X.presheaf.stalk (X.reductionι y))] :
    (normalizationFiberIsoSpecStalkAtReduction X y).hom ≫
      X.normalizationTo.fiberι (X.reductionι y) =
        normalizationStalkFiberToNormalizationAtReduction X y := by
  dsimp only [normalizationFiberIsoSpecStalkAtReduction,
    normalizationStalkFiberToNormalizationAtReduction]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    normalizationFiberReductionIso_inv_fiberι,
    normalizationFiberIsoSpecStalkOfAffine_hom_fiberι_assoc]
  rfl

/-- Map the closed normalized stalk fiber into the normalization via a reduced affine
chart and the canonical comparison with the reduction. -/
noncomputable def normalizationStalkFiberToNormalization (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ⟶ X.normalization := by
  let y := (reductionHomeomorph X).symm x
  have hy : X.reductionι y = x := (reductionHomeomorph X).apply_symm_apply x
  letI : _root_.IsReduced (X.presheaf.stalk (X.reductionι y)) := by rw [hy]; infer_instance
  exact hy ▸ normalizationStalkFiberToNormalizationAtReduction X y

private theorem transport_hom_fiberι (X : Scheme.{u})
    [HasFiniteIrreducibleComponentsOnCompactOpens X] {x x' : X} (h : x = x')
    (e : Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ≅ X.normalizationTo.fiber x)
    (a : Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ⟶ X.normalization)
    (he : e.hom ≫ X.normalizationTo.fiberι x = a) :
    (show Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x')).Fiber
        (_root_.Normalization.normalizationRing (X.presheaf.stalk x')))) ≅
        X.normalizationTo.fiber x' from h ▸ e).hom ≫ X.normalizationTo.fiberι x' =
      (show Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x')).Fiber
        (_root_.Normalization.normalizationRing (X.presheaf.stalk x')))) ⟶ X.normalization from h ▸ a) := by
  cases h
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- The forward stalk-fiber comparison induces the specified map into the normalization. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalk_hom_fiberι (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    (normalizationFiberIsoSpecStalk X x).hom ≫ X.normalizationTo.fiberι x =
      normalizationStalkFiberToNormalization X x := by
  let y := (reductionHomeomorph X).symm x
  have hy : X.reductionι y = x := (reductionHomeomorph X).apply_symm_apply x
  letI : _root_.IsReduced (X.presheaf.stalk (X.reductionι y)) := by rw [hy]; infer_instance
  exact transport_hom_fiberι X hy (normalizationFiberIsoSpecStalkAtReduction X y)
    (normalizationStalkFiberToNormalizationAtReduction X y)
    (normalizationFiberIsoSpecStalkAtReduction_hom_fiberι X y)

private theorem transport_hom_residueField (X : Scheme.{u})
    [HasFiniteIrreducibleComponentsOnCompactOpens X] {x x' : X} (h : x = x')
    (e : Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).Fiber
      (_root_.Normalization.normalizationRing (X.presheaf.stalk x)))) ≅ X.normalizationTo.fiber x)
    (he : e.hom ≫ X.normalizationTo.fiberToSpecResidueField x =
      normalizationStalkFiberToResidueField X x) :
    (show Spec (CommRingCat.of ((IsLocalRing.maximalIdeal (X.presheaf.stalk x')).Fiber
        (_root_.Normalization.normalizationRing (X.presheaf.stalk x')))) ≅
        X.normalizationTo.fiber x' from h ▸ e).hom ≫
      X.normalizationTo.fiberToSpecResidueField x' = normalizationStalkFiberToResidueField X x' := by
  cases h
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- The forward stalk-fiber comparison preserves the residue-field projection. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalk_hom_residueField (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    (normalizationFiberIsoSpecStalk X x).hom ≫ X.normalizationTo.fiberToSpecResidueField x =
      normalizationStalkFiberToResidueField X x := by
  let y := (reductionHomeomorph X).symm x
  have hy : X.reductionι y = x := (reductionHomeomorph X).apply_symm_apply x
  letI : _root_.IsReduced (X.presheaf.stalk (X.reductionι y)) := by rw [hy]; infer_instance
  exact transport_hom_residueField X hy (normalizationFiberIsoSpecStalkAtReduction X y)
    (normalizationFiberIsoSpecStalkAtReduction_hom_residueField X y)


/-- The reverse stalk-fiber comparison preserves the normalization projection. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalk_inv_fiberι (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    (normalizationFiberIsoSpecStalk X x).inv ≫ normalizationStalkFiberToNormalization X x =
      X.normalizationTo.fiberι x := by
  rw [← normalizationFiberIsoSpecStalk_hom_fiberι, Iso.inv_hom_id_assoc]

/-- The reverse stalk-fiber comparison preserves the residue-field projection. -/
@[reassoc (attr := simp)]
theorem normalizationFiberIsoSpecStalk_inv_residueField (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    (normalizationFiberIsoSpecStalk X x).inv ≫ normalizationStalkFiberToResidueField X x =
      X.normalizationTo.fiberToSpecResidueField x := by
  rw [← normalizationFiberIsoSpecStalk_hom_residueField, Iso.inv_hom_id_assoc]

/-- The map from the closed normalized stalk fiber is over the original scheme. -/
@[reassoc]
theorem normalizationStalkFiberToNormalization_comp (X : Scheme.{u})
    [IsLocallyNoetherian X] (x : X) [_root_.IsReduced (X.presheaf.stalk x)] :
    normalizationStalkFiberToNormalization X x ≫ X.normalizationTo =
      normalizationStalkFiberToResidueField X x ≫ X.fromSpecResidueField x := by
  rw [← normalizationFiberIsoSpecStalk_hom_fiberι, Category.assoc,
    X.normalizationTo.fiber_fac, normalizationFiberIsoSpecStalk_hom_residueField_assoc]

end StalkFiber

end AlgebraicGeometry.Scheme.Normalization
