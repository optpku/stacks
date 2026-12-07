module

public import ReasLib.RingTheory.Localization.TotalQuotient.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.GenericPoints

/-!
# Finite affine descent for localized sections

Under the geometric hypotheses of Stacks, Tag 0EN6, the actual localization
presheaf has unique gluing on finite jointly surjective affine étale families.
The coefficient comparison is canonical and uses the total quotient ring of the
actual base chart. Its construction is independent of the geometric hypotheses;
these hypotheses enter only the bijectivity and gluing proofs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.AlgebraicSpace

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The original finite-component hypothesis supplies finite minimal primes on
all affine étale chart rings, without a sheafness hypothesis. -/
theorem affineDescent_chart_finite_minimalPrimes
    [HasFiniteIrreducibleComponentsOnCompactOpens X] (U : affineEtaleSite X) :
    (minimalPrimes Γ(U.obj.left.left, ⊤)).Finite := by
  letI : Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.obj.left.left :=
    (HasFiniteIrreducibleComponentsOnCompactOpens.iff_forallEtale X).mp
      inferInstance U.obj.left U.obj.hom
        (U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left))
  exact Scheme.affineOpen_sections_finite_minimalPrimes
    ⟨⊤, isAffineOpen_top U.obj.left.left⟩

/-- Under the original weak-assassin hypothesis, weakly associated points of
each chart are generic. This uses only the chart and its actual map to `X`. -/
theorem affineDescent_chart_weakAss_subset_genericPoints
    (hweak : X.weakAss ⊆ codimZeroPoints X) (U : affineEtaleSite X) :
    U.obj.left.left.weakAss ⊆ _root_.genericPoints U.obj.left.left := by
  intro x hx
  have he : Etale U.obj.hom := U.obj.prop
  have hw : Points.map U.obj.hom (ofOver.pointsEquiv U.obj.left x) ∈ X.weakAss :=
    ⟨U.obj.left, U.obj.hom, x, he, rfl, hx⟩
  exact (localRingDimAt_eq_zero_iff_forallEtaleAt_mem_genericPoints _).mp
    (hweak hw) U.obj.left U.obj.hom x
      (U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left)) rfl

/-- The original geometric weak-assassin condition gives exactly the ring
hypothesis needed by total-quotient base change on every affine chart. -/
theorem affineDescent_chart_weaklyAssociatedPrimes_subset_minimalPrimes
    (hweak : X.weakAss ⊆ codimZeroPoints X) (U : affineEtaleSite X) :
    weaklyAssociatedPrimes Γ(U.obj.left.left, ⊤) Γ(U.obj.left.left, ⊤) ⊆
      minimalPrimes Γ(U.obj.left.left, ⊤) := by
  intro p hp
  let Y := U.obj.left.left
  let q : PrimeSpectrum Γ(Y, ⊤) := ⟨p, hp.isPrime⟩
  let hY := isAffineOpen_top Y
  have hw : hY.fromSpec q ∈ Y.weakAss := by
    apply (Scheme.Modules.mem_weaklyAssociatedPrimes_sections_iff_fromSpec_mem_weakAss
      (SheafOfModules.unit Y.ringCatSheaf) hY q).mp
    exact hp
  have hg := affineDescent_chart_weakAss_subset_genericPoints hweak U hw
  have he := (inferInstance : AlgebraicGeometry.IsOpenImmersion hY.fromSpec).base_open
  have hc := preimage_mem_irreducibleComponents hg he
    (show (closure {hY.fromSpec q} ∩ Set.range hY.fromSpec).Nonempty from
      ⟨hY.fromSpec q, subset_closure (Set.mem_singleton _), q, rfl⟩)
  rw [he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous] at hc
  have hsingleton : (hY.fromSpec.base : (Spec Γ(Y, ⊤)) → Y) ⁻¹'
      ({hY.fromSpec q} : Set Y) = {q} := by
    ext z
    change hY.fromSpec.base z = hY.fromSpec.base q ↔ z = q
    exact he.injective.eq_iff
  have hq : q ∈ _root_.genericPoints (PrimeSpectrum Γ(Y, ⊤)) :=
    (congrArg (fun A : Set (Spec Γ(Y, ⊤)) ↦
      closure A ∈ irreducibleComponents (Spec Γ(Y, ⊤))) hsingleton).mp hc
  exact (PrimeSpectrum.mem_genericPoints_iff_mem_minimalPrimes _ q).mp hq

/-- The two ring-theoretic hypotheses for total-quotient base change hold
simultaneously on every affine étale chart under the original geometric hypotheses. -/
theorem affineDescent_chart_ringConditions
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (U : affineEtaleSite X) :
    (minimalPrimes Γ(U.obj.left.left, ⊤)).Finite ∧
      weaklyAssociatedPrimes Γ(U.obj.left.left, ⊤) Γ(U.obj.left.left, ⊤) ⊆
        minimalPrimes Γ(U.obj.left.left, ⊤) :=
  ⟨affineDescent_chart_finite_minimalPrimes U,
    affineDescent_chart_weaklyAssociatedPrimes_subset_minimalPrimes hweak U⟩

/-- The specified base-change map for the actual chart rings is bijective.
The ring hypotheses are derived from the geometric hypotheses, rather than
requested as independent certificates from the caller. -/
theorem affineDescent_chart_baseChange_bijective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (he : AlgebraicGeometry.Etale f.hom.left.left) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
      HasRingHomProperty.appTop @AlgebraicGeometry.Etale f.hom.left.left he
    Function.Bijective (Localization.totalQuotientBaseChange
      (R := Γ(U.obj.left.left, ⊤)) (S := Γ(V.obj.left.left, ⊤))) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    HasRingHomProperty.appTop @AlgebraicGeometry.Etale f.hom.left.left he
  exact Localization.totalQuotientBaseChange_bijective_of_etale
    (affineDescent_chart_finite_minimalPrimes U)
    (affineDescent_chart_weaklyAssociatedPrimes_subset_minimalPrimes hweak U)

namespace AffineLocalizationDescent

/-- The structure ring of an affine chart is the explicit universe lift of its global sections. -/
def structureEquiv (U : affineEtaleSite X) :
    (commStructureSheafLift X).obj.obj (op U.obj) ≃+* Γ(U.obj.left.left, ⊤) :=
  ULift.ringEquiv

/-- Remove the universe lift from the canonical total quotient ring. -/
noncomputable def quotientStructureEquiv (U : affineEtaleSite X) :
    Localization.totalQuotientRing ((commStructureSheafLift X).obj.obj (op U.obj)) ≃+*
      Localization.totalQuotientRing Γ(U.obj.left.left, ⊤) :=
  IsLocalization.ringEquivOfRingEquiv
    (M := nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
    (T := nonZeroDivisors Γ(U.obj.left.left, ⊤)) _ _
    (structureEquiv U) (MulEquivClass.map_nonZeroDivisors (structureEquiv U))

@[simp] theorem quotientStructureEquiv_algebraMap (U : affineEtaleSite X)
    (a : (commStructureSheafLift X).obj.obj (op U.obj)) :
    quotientStructureEquiv U (algebraMap _ _ a) =
      algebraMap Γ(U.obj.left.left, ⊤)
        (Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) a.down :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (S := Localization.totalQuotientRing ((commStructureSheafLift X).obj.obj (op U.obj)))
    (Q := Localization.totalQuotientRing Γ(U.obj.left.left, ⊤))
    (M := nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
    (T := nonZeroDivisors Γ(U.obj.left.left, ⊤))
    (j := structureEquiv U)
    (MulEquivClass.map_nonZeroDivisors (structureEquiv U)) a

noncomputable def sectionsEquiv (U : affineEtaleSite X) :
    (regularStructureSections X).localizationPresheaf.obj (op U.obj) ≃+*
      Localization.totalQuotientRing Γ(U.obj.left.left, ⊤) :=
  (affineEtale_localizationEquiv U).toRingEquiv.trans (quotientStructureEquiv U)

@[simp] theorem sectionsEquiv_algebraMap (U : affineEtaleSite X)
    (a : (commStructureSheafLift X).obj.obj (op U.obj)) :
    sectionsEquiv U (algebraMap _ _ a) =
      algebraMap Γ(U.obj.left.left, ⊤) (Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) a.down := by
  change quotientStructureEquiv U (affineEtale_localizationEquiv U (algebraMap _ _ a)) = _
  rw [AlgEquiv.commutes, quotientStructureEquiv_algebraMap]

noncomputable def quotientRestriction {V U : affineEtaleSite X} (f : V ⟶ U) :
    Localization.totalQuotientRing Γ(U.obj.left.left, ⊤) →+*
      Localization.totalQuotientRing Γ(V.obj.left.left, ⊤) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  exact Localization.totalQuotientAlgMap.toRingHom

@[simp] theorem quotientRestriction_algebraMap {V U : affineEtaleSite X} (f : V ⟶ U)
    (a : Γ(U.obj.left.left, ⊤)) :
    quotientRestriction f (algebraMap _ _ a) = algebraMap _ _ (f.hom.left.left.appTop a) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  exact Localization.totalQuotientMap_apply _
    Localization.algebraMap_nonZeroDivisors_le_comap_of_flat a

/-- The unlifted total-quotient comparison respects the actual presheaf restriction. -/
theorem sectionsEquiv_naturality {V U : affineEtaleSite X} (f : V ⟶ U) :
    (sectionsEquiv V).toRingHom.comp
      ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom =
    (quotientRestriction f).comp (sectionsEquiv U).toRingHom := by
  apply IsLocalization.ringHom_ext ((regularStructureSections X).obj (op U.obj))
  ext a
  have hn := DFunLike.congr_fun (affineEtale_localizationEquiv_naturality f)
    (algebraMap ((commStructureSheafLift X).obj.obj (op U.obj)) _ a)
  change affineEtale_localizationEquiv V
    (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
      (algebraMap _ _ a)) = Localization.totalQuotientMap
        ((commStructureSheafLift X).obj.map f.hom.op).hom
        (affineEtale_structureRestriction_nonZeroDivisors f)
        (affineEtale_localizationEquiv U (algebraMap _ _ a)) at hn
  rw [AlgEquiv.commutes, Localization.totalQuotientMap_apply] at hn
  change quotientStructureEquiv V (affineEtale_localizationEquiv V
      (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
        (algebraMap _ _ a))) =
    quotientRestriction f (quotientStructureEquiv U
      (affineEtale_localizationEquiv U (algebraMap _ _ a)))
  rw [hn, quotientStructureEquiv_algebraMap, AlgEquiv.commutes,
    quotientStructureEquiv_algebraMap, quotientRestriction_algebraMap]
  rfl

/-- The canonical forward coefficient map; its construction needs no finite-component hypothesis. -/
noncomputable def tensorToSections {V U : affineEtaleSite X} (f : V ⟶ U) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    Γ(V.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)]
      Localization.totalQuotientRing Γ(U.obj.left.left, ⊤) →+
        (regularStructureSections X).localizationPresheaf.obj (op V.obj) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  exact (sectionsEquiv V).symm.toAddEquiv.toAddMonoidHom.comp
    (Localization.totalQuotientBaseChange.toAddMonoidHom.comp
      (Algebra.TensorProduct.comm _ _ _).toAddEquiv.toAddMonoidHom)

@[simp] theorem tensorToSections_tmul {V U : affineEtaleSite X} (f : V ⟶ U)
    (b : Γ(V.obj.left.left, ⊤))
    (q : Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    tensorToSections f (b ⊗ₜ[Γ(U.obj.left.left, ⊤)] q) =
      algebraMap ((commStructureSheafLift X).obj.obj (op V.obj)) _
        (ULift.up b : (commStructureSheafLift X).obj.obj (op V.obj)) *
        ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
          ((sectionsEquiv U).symm q) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  apply (sectionsEquiv V).injective
  change sectionsEquiv V ((sectionsEquiv V).symm
    (Localization.totalQuotientBaseChange (q ⊗ₜ[Γ(U.obj.left.left, ⊤)] b))) = _
  rw [RingEquiv.apply_symm_apply]
  rw [Localization.totalQuotientBaseChange_tmul, map_mul, sectionsEquiv_algebraMap]
  have h := DFunLike.congr_fun (sectionsEquiv_naturality f) ((sectionsEquiv U).symm q)
  change sectionsEquiv V
    (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
      ((sectionsEquiv U).symm q)) = quotientRestriction f
        (sectionsEquiv U ((sectionsEquiv U).symm q)) at h
  rw [RingEquiv.apply_symm_apply] at h
  rw [h, mul_comm]
  rfl

/-- Equality of chart arrows also identifies the coefficient formula, including its scalar action. -/
theorem tensorToSections_tmul_congr {V U : affineEtaleSite X}
    {f g : V ⟶ U} (h : f = g) (b : Γ(V.obj.left.left, ⊤))
    (q : Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) :
    (letI := f.hom.left.left.appTop.hom.toAlgebra;
      tensorToSections f (b ⊗ₜ[Γ(U.obj.left.left, ⊤)] q)) =
    (letI := g.hom.left.left.appTop.hom.toAlgebra;
      tensorToSections g (b ⊗ₜ[Γ(U.obj.left.left, ⊤)] q)) := by
  subst g
  rfl

/-- The coefficient map is the prescribed lifted base-change comparison under the
canonical removal of universe lifts. This pins its formula to the existing owner. -/
theorem tensorToSections_lifted_tmul {V U : affineEtaleSite X} (f : V ⟶ U)
    (q : Localization.totalQuotientRing ((commStructureSheafLift X).obj.obj (op U.obj)))
    (b : (commStructureSheafLift X).obj.obj (op V.obj)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    letI := ((commStructureSheafLift X).obj.map f.hom.op).hom.toAlgebra
    letI := (affineEtale_structureRestriction_etale f).toAlgebra
    tensorToSections f (b.down ⊗ₜ[Γ(U.obj.left.left, ⊤)] quotientStructureEquiv U q) =
      (affineEtale_localizationEquiv V).symm
        (Localization.totalQuotientBaseChange
          (q ⊗ₜ[(commStructureSheafLift X).obj.obj (op U.obj)] b)) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI := ((commStructureSheafLift X).obj.map f.hom.op).hom.toAlgebra
  letI := (affineEtale_structureRestriction_etale f).toAlgebra
  have hq : (sectionsEquiv U).symm (quotientStructureEquiv U q) =
      (affineEtale_localizationEquiv U).symm q := by
    apply (sectionsEquiv U).injective
    rw [RingEquiv.apply_symm_apply]
    change quotientStructureEquiv U q = quotientStructureEquiv U
      (affineEtale_localizationEquiv U ((affineEtale_localizationEquiv U).symm q))
    rw [AlgEquiv.apply_symm_apply]
  rw [tensorToSections_tmul, hq]
  apply (affineEtale_localizationEquiv V).injective
  rw [map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply,
    affineEtale_totalQuotientBaseChange_tmul]
  exact mul_comm _ _

theorem tensorToSections_bijective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {V U : affineEtaleSite X} (f : V ⟶ U) :
    Function.Bijective (tensorToSections f) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  exact (sectionsEquiv V).symm.bijective.comp
    ((Localization.totalQuotientBaseChangeEquiv
      (affineDescent_chart_finite_minimalPrimes U)
      (affineDescent_chart_weaklyAssociatedPrimes_subset_minimalPrimes hweak U)).bijective.comp
        (Algebra.TensorProduct.comm _ _ _).bijective)
/-- The overlap cone whose underlying scheme is the actual scheme fiber product. -/
noncomputable def overlapCone {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    PullbackCone f g := by
  let a := f.hom.left.left
  let b := g.hom.left.left
  let P := pullback a b
  let POver : Over S := Over.mk (pullback.fst a b ≫ V.obj.left.hom)
  let p₁ : POver ⟶ V.obj.left := Over.homMk (pullback.fst a b) rfl
  let p₂ : POver ⟶ W.obj.left := Over.homMk (pullback.snd a b) (by
    change pullback.snd a b ≫ W.obj.left.hom = pullback.fst a b ≫ V.obj.left.hom
    rw [← f.hom.left.w, ← g.hom.left.w, ← Category.assoc,
      ← Category.assoc, pullback.condition])
  letI := affineEtale_chartMap_etale g
  letI : AlgebraicGeometry.Etale p₁.left := inferInstanceAs
    (AlgebraicGeometry.Etale (pullback.fst a b))
  letI : IsAffine POver.left := inferInstanceAs (IsAffine P)
  letI : AlgebraicSpace.Etale V.obj.hom := V.obj.prop
  letI : AlgebraicSpace.Etale ((ofOverFunctor S).map p₁ ≫ V.obj.hom) :=
    smallEtaleSite.etale_precomp p₁ V.obj.hom
  let chart : affineEtaleSite X := affineEtaleSite.mk
    ((ofOverFunctor S).map p₁ ≫ V.obj.hom)
  let first : chart ⟶ V := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₁ trivial rfl)
  let second : chart ⟶ W := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₂ trivial (by
      have fw : yoneda.map f.hom.left ≫ U.obj.hom = V.obj.hom := f.hom.w
      have gw : yoneda.map g.hom.left ≫ U.obj.hom = W.obj.hom := g.hom.w
      change yoneda.map p₂ ≫ W.obj.hom = yoneda.map p₁ ≫ V.obj.hom
      rw [← fw, ← gw, ← Category.assoc, ← Category.assoc,
        ← yoneda.map_comp, ← yoneda.map_comp]
      congr 2
      ext : 1
      exact (pullback.condition (f := a) (g := b)).symm))
  exact PullbackCone.mk first second (by
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    ext : 1
    exact pullback.condition)

@[simp] theorem overlapCone_pt {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    (overlapCone f g).pt.obj.left.left = pullback f.hom.left.left g.hom.left.left := rfl
@[simp] theorem overlapCone_fst {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    (overlapCone f g).fst.hom.left.left = pullback.fst f.hom.left.left g.hom.left.left := rfl
@[simp] theorem overlapCone_snd {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    (overlapCone f g).snd.hom.left.left = pullback.snd f.hom.left.left g.hom.left.left := rfl

/-- The new overlap cone uses precisely the two restrictions certified by the
existing canonical tensor/overlap comparison. -/
theorem overlapCone_sectionsIso_restrictions {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) (i j : Fin n) :
    letI := (f i).hom.left.left.appTop.hom.toAlgebra
    letI := (f j).hom.left.left.appTop.hom.toAlgebra
    ∀ (a : Γ((V i).obj.left.left, ⊤)) (b : Γ((V j).obj.left.left, ⊤)),
      (affineEtaleSite.overlapSectionsIso V f i j).hom (a ⊗ₜ[Γ(U.obj.left.left, ⊤)] 1) =
        (overlapCone (f i) (f j)).fst.hom.left.left.appTop a ∧
      (affineEtaleSite.overlapSectionsIso V f i j).hom (1 ⊗ₜ[Γ(U.obj.left.left, ⊤)] b) =
        (overlapCone (f i) (f j)).snd.hom.left.left.appTop b := by
  letI := (f i).hom.left.left.appTop.hom.toAlgebra
  letI := (f j).hom.left.left.appTop.hom.toAlgebra
  intro a b
  obtain ⟨h₁, h₂⟩ := affineEtaleSite.overlapSectionsIso_restrictions V f i j
  exact ⟨congrArg (fun k ↦ k.hom a) h₁, congrArg (fun k ↦ k.hom b) h₂⟩

@[simp] theorem restriction_algebraMap {V U : affineEtaleSite X} (f : V ⟶ U)
    (a : (commStructureSheafLift X).obj.obj (op U.obj)) :
    ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
      (algebraMap _ _ a) = algebraMap _ _
        (((commStructureSheafLift X).obj.map f.hom.op).hom a) :=
  IsLocalization.map_eq ((regularStructureSections X).map f.hom.op) a

@[simp] theorem tensorToSections_one_tmul {V U : affineEtaleSite X} (f : V ⟶ U)
    (q : Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    tensorToSections f ((1 : Γ(V.obj.left.left, ⊤)) ⊗ₜ[Γ(U.obj.left.left, ⊤)] q) =
      ((regularStructureSections X).localizationPresheaf.map f.hom.op).hom
        ((sectionsEquiv U).symm q) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  rw [tensorToSections_tmul]
  change algebraMap ((commStructureSheafLift X).obj.obj (op V.obj)) _ (1 :
    (commStructureSheafLift X).obj.obj (op V.obj)) * _ = _
  rw [map_one, one_mul]

@[simp] theorem restriction_comp_apply {W V U : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V)
    (s : (regularStructureSections X).localizationPresheaf.obj (op U.obj)) :
    ((regularStructureSections X).localizationPresheaf.map g.hom.op).hom
      (((regularStructureSections X).localizationPresheaf.map f.hom.op).hom s) =
        ((regularStructureSections X).localizationPresheaf.map (g ≫ f).hom.op).hom s := by
  rw [affineEtale_localizationRestriction_comp]
  rfl

/-- A tensor generator restricts by the actual structure-section restriction. -/
theorem tensorToSections_restrict_tmul {W V U : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V)
    (b : Γ(V.obj.left.left, ⊤))
    (q : Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
    ((regularStructureSections X).localizationPresheaf.map g.hom.op).hom
      (tensorToSections f (b ⊗ₜ[Γ(U.obj.left.left, ⊤)] q)) =
    tensorToSections (g ≫ f) (g.hom.left.left.appTop b ⊗ₜ[Γ(U.obj.left.left, ⊤)] q) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
  rw [tensorToSections_tmul, tensorToSections_tmul, map_mul,
    restriction_algebraMap, restriction_comp_apply]
  rfl
-- The explicit affine-overlap transports make kernel checking expensive.
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The coefficient Čech difference computes the two actual localization restrictions. -/
theorem cechDifference_toSections {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
    ∀ (x : ∀ i, Γ((V i).obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)]
      Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) (i j : Fin n),
    tensorToSections ((overlapCone (f i) (f j)).fst ≫ f i)
      ((affineEtaleSite.finiteFamily V f).cechDifference
        (Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)) x i j) =
      ((regularStructureSections X).localizationPresheaf.map
        (overlapCone (f i) (f j)).fst.hom.op).hom (tensorToSections (f i) (x i)) -
      ((regularStructureSections X).localizationPresheaf.map
        (overlapCone (f i) (f j)).snd.hom.op).hom (tensorToSections (f j) (x j)) := by
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  intro x i j
  let F := affineEtaleSite.finiteFamily V f
  let M := Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)
  let C := overlapCone (f i) (f j)
  letI := (C.fst ≫ f i).hom.left.left.appTop.hom.toAlgebra
  have h (y : (∀ i, Γ((V i).obj.left.left, ⊤)) ⊗[Γ(U.obj.left.left, ⊤)] M) :
      tensorToSections (C.fst ≫ f i)
        (F.cechDifference M (F.cechZeroEquiv M y) i j) =
      ((regularStructureSections X).localizationPresheaf.map C.fst.hom.op).hom
          (tensorToSections (f i) (F.cechZeroEquiv M y i)) -
        ((regularStructureSections X).localizationPresheaf.map C.snd.hom.op).hom
          (tensorToSections (f j) (F.cechZeroEquiv M y j)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, sub_zero]
    | tmul a q =>
      rw [F.cechDifference_tmul]
      change tensorToSections (C.fst ≫ f i)
          ((C.fst.hom.left.left.appTop (a i) - C.snd.hom.left.left.appTop (a j)) ⊗ₜ[_] q) =
        ((regularStructureSections X).localizationPresheaf.map C.fst.hom.op).hom
          (tensorToSections (f i) (a i ⊗ₜ[_] q)) -
        ((regularStructureSections X).localizationPresheaf.map C.snd.hom.op).hom
          (tensorToSections (f j) (a j ⊗ₜ[_] q))
      have hl := tensorToSections_restrict_tmul (f i) C.fst (a i) q
      have hr := tensorToSections_restrict_tmul (f j) C.snd (a j) q
      have hr' :
          tensorToSections (C.fst ≫ f i)
            (C.snd.hom.left.left.appTop (a j) ⊗ₜ[Γ(U.obj.left.left, ⊤)] q) =
          ((regularStructureSections X).localizationPresheaf.map C.snd.hom.op).hom
            (tensorToSections (f j) (a j ⊗ₜ[Γ(U.obj.left.left, ⊤)] q)) := by
        exact (tensorToSections_tmul_congr C.condition
          (C.snd.hom.left.left.appTop (a j)) q).trans hr.symm
      calc
        _ = tensorToSections (C.fst ≫ f i)
            ((C.fst.hom.left.left.appTop (a i) ⊗ₜ[Γ(U.obj.left.left, ⊤)] q) -
              (C.snd.hom.left.left.appTop (a j) ⊗ₜ[Γ(U.obj.left.left, ⊤)] q)) :=
          congrArg (tensorToSections (C.fst ≫ f i)) (TensorProduct.sub_tmul _ _ _)
        _ = _ := (map_sub (tensorToSections (C.fst ≫ f i)) _ _).trans
          (congrArg₂ (· - ·) hl.symm hr')
    | add y z hy hz =>
      simp only [map_add, Pi.add_apply] at *
      exact (congrArg₂ (· + ·) hy hz).trans (sub_add_sub_comm _ _ _ _)
  have hh := h ((F.cechZeroEquiv M).symm x)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh
set_option maxHeartbeats 1600000 in
/-- Actual localized sections glue uniquely on finite jointly surjective affine étale families.
Compatibility is equality of the two actual restrictions to the scheme fiber products. -/
theorem finiteFamily_existsUnique
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (s : ∀ i, (regularStructureSections X).localizationPresheaf.obj (op (V i).obj))
    (hs : ∀ i j,
      ((regularStructureSections X).localizationPresheaf.map
        (overlapCone (f i) (f j)).fst.hom.op).hom (s i) =
      ((regularStructureSections X).localizationPresheaf.map
        (overlapCone (f i) (f j)).snd.hom.op).hom (s j)) :
    ∃! t : (regularStructureSections X).localizationPresheaf.obj (op U.obj),
      ∀ i, ((regularStructureSections X).localizationPresheaf.map (f i).hom.op).hom t =
        s i := by
  classical
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  let F := affineEtaleSite.finiteFamily V f
  let M := Localization.totalQuotientRing Γ(U.obj.left.left, ⊤)
  have hpre : ∀ i, ∃ x : Γ((V i).obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] M,
      tensorToSections (f i) x = s i :=
    fun i ↦ (tensorToSections_bijective hweak (f i)).surjective (s i)
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hpre
  have hdiff : F.cechDifference M x = 0 := by
    ext i j
    apply (tensorToSections_bijective hweak
      ((overlapCone (f i) (f j)).fst ≫ f i)).injective
    change tensorToSections ((overlapCone (f i) (f j)).fst ≫ f i)
      (F.cechDifference M x i j) =
      tensorToSections ((overlapCone (f i) (f j)).fst ≫ f i) 0
    rw [map_zero, cechDifference_toSections V f x i j,
      hx i, hx j, hs i j, sub_self]
  obtain ⟨m, hm, hu⟩ := affineEtaleSite.finiteFamily_moduleCech_existsUnique
    V f (fun i ↦ affineEtale_chartMap_etale (f i)) hc M x hdiff
  refine ⟨(sectionsEquiv U).symm m, ?_, ?_⟩
  · intro i
    have h := congrArg (fun y ↦ tensorToSections (f i) (y i)) hm
    change tensorToSections (f i) ((1 : Γ((V i).obj.left.left, ⊤)) ⊗ₜ[_] m) =
      tensorToSections (f i) (x i) at h
    rw [tensorToSections_one_tmul (f i) m, hx i] at h
    exact h
  · intro t ht
    apply (sectionsEquiv U).injective
    rw [RingEquiv.apply_symm_apply]
    apply hu
    funext i
    apply (tensorToSections_bijective hweak (f i)).injective
    rw [AffineFamilyOver.cechAugmentation_apply, tensorToSections_one_tmul,
      RingEquiv.symm_apply_apply, ht i, hx i]

/-- The usual presheaf matching condition implies the explicit overlap condition. -/
theorem finiteFamily_existsUnique_of_compatible
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (s : ∀ i, (regularStructureSections X).localizationPresheaf.obj (op (V i).obj))
    (hs : ∀ (i j : Fin n) (W : affineEtaleSite X) (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j →
      ((regularStructureSections X).localizationPresheaf.map a.hom.op).hom (s i) =
      ((regularStructureSections X).localizationPresheaf.map b.hom.op).hom (s j)) :
    ∃! t : (regularStructureSections X).localizationPresheaf.obj (op U.obj),
      ∀ i, ((regularStructureSections X).localizationPresheaf.map (f i).hom.op).hom t =
        s i :=
  finiteFamily_existsUnique hweak V f hc s (fun i j ↦ hs i j
    (overlapCone (f i) (f j)).pt (overlapCone (f i) (f j)).fst
      (overlapCone (f i) (f j)).snd (overlapCone (f i) (f j)).condition)


/- The preceding gluing theorem is exactly the arrows formulation of the
   sheaf condition for every finite affine covering presieve. -/
theorem finiteFamily_localizationPresheaf_isSheafFor
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Presieve.IsSheafFor
      ((affineEtaleInclusion X).op ⋙
        (regularStructureSections X).localizationPresheaf ⋙
        (CategoryTheory.forget CommRingCat))
      (@Presieve.ofArrows _ _ U (Fin n) V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact finiteFamily_existsUnique_of_compatible hweak V f hc x
    (fun i j W a b hab => hx i j W a b hab)

/- A covering sieve has affine arrows through every point, including the
   transitive closure used to form the Grothendieck topology. -/
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem affineEtaleTopology_covering_point
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U)
    (Y : affineEtaleSite X) (q : Y ⟶ U) (x : Y.obj.left.left) :
    ∃ (V : affineEtaleSite X) (f : V ⟶ Y),
      AlgebraicGeometry.Etale f.hom.left.left ∧ R (f ≫ q) ∧
        ∃ y : V.obj.left.left, f.hom.left.left y = x := by
  have lift : ∀ {U : affineEtaleSite X} {R : Sieve U},
      R ∈ affineEtaleTopology X U →
      ∀ (Y : affineEtaleSite X) (q : Y ⟶ U) (x : Y.obj.left.left),
        ∃ (V : affineEtaleSite X) (f : V ⟶ Y),
          AlgebraicGeometry.Etale f.hom.left.left ∧ R (f ≫ q) ∧
            ∃ y : V.obj.left.left, f.hom.left.left y = x := by
    intro U R hR
    induction hR with
    | of U R hR =>
        intro Y q x
        obtain ⟨hsmall, _⟩ := hR
        obtain ⟨V, f, he, hgen, y, hy⟩ :=
          affineEtaleInclusion_precoverage_point hsmall Y q.hom x
        refine ⟨V, f, he, ?_, y, hy⟩
        have hpush :
            (Sieve.generate R).functorPushforward (affineEtaleInclusion X)
              ((affineEtaleInclusion X).map (f ≫ q)) := by
          rw [← Sieve.generate_map_eq_functorPushforward]
          exact hgen
        exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful
          (affineEtaleInclusion X) (Sieve.generate R) (f ≫ q)).mp hpush
    | top U =>
        intro Y q x
        exact ⟨Y, 𝟙 Y, inferInstance, trivial, x, rfl⟩
    | pullback U R hR Y' g ih =>
        intro Y q x
        simpa only [Sieve.pullback_apply, Category.assoc] using ih Y (q ≫ g) x
    | transitive U R T hR hT ihR ihT =>
        intro Y q x
        obtain ⟨V, f, he, hRf, y, hy⟩ := ihR Y q x
        obtain ⟨W, g, hg, hTg, z, hz⟩ := ihT hRf V (𝟙 V) y
        letI := he
        letI := hg
        refine ⟨W, g ≫ f, inferInstanceAs
          (AlgebraicGeometry.Etale (g.hom.left.left ≫ f.hom.left.left)), ?_, z, ?_⟩
        · change T ((g ≫ 𝟙 _) ≫ (f ≫ q)) at hTg
          simpa only [Category.comp_id, Category.assoc] using hTg
        · change f.hom.left.left (g.hom.left.left z) = x
          rw [hz, hy]
  exact lift hR Y q x

/- A covering sieve on an affine chart therefore has a finite affine étale
   refinement. -/
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem affineEtaleTopology_finite_refinement
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    ∃ (n : ℕ) (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U),
      (∀ i, AlgebraicGeometry.Etale (f i).hom.left.left) ∧
      (affineEtaleSite.finiteFamily V f).Covers ∧
      (∀ i, R (f i)) := by
  classical
  let I := Σ V : affineEtaleSite X, {f : V ⟶ U // R f}
  let W (i : I) : affineEtaleSite X := i.1
  let g (i : I) : W i ⟶ U := i.2.1
  have he (i : I) : AlgebraicGeometry.Etale (g i).hom.left.left :=
    affineEtale_chartMap_etale (g i)
  have hits (x : U.obj.left.left) :
      ∃ i : I, x ∈ Set.range (g i).hom.left.left := by
    obtain ⟨V, f, hf, hRf, y, hy⟩ := affineEtaleTopology_covering_point hR U (𝟙 U) x
    exact ⟨⟨V, f, hRf⟩, y, by simpa only [Category.comp_id] using hy⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : I ↦ Set.range (g i).hom.left.left)
    (fun i ↦ by
      letI := he i
      exact (Scheme.Hom.isOpenMap (g i).hom.left.left).isOpen_range)
    (by intro x _; simpa only [Set.mem_iUnion] using hits x)
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin s
  let e : Fin n ≃ s := e₀.symm
  let V : Fin n → affineEtaleSite X := fun i ↦ W (e i).val
  let f : ∀ i, V i ⟶ U := fun i ↦ g (e i).val
  refine ⟨n, V, f, ?_, ?_, ?_⟩
  · intro i
    exact he (e i).val
  · intro x
    have hx := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, hi, y, hy⟩ := hx
    refine ⟨e.symm ⟨i, hi⟩, ?_⟩
    change x ∈ Set.range (g (e (e.symm ⟨i, hi⟩)).val).hom.left.left
    rw [Equiv.apply_symm_apply]
    exact ⟨y, hy⟩
  · intro i
    exact (e i).val.2.property

/-- Finite affine descent detects equality on every covering sieve. -/
theorem localizationPresheaf_isSeparatedFor_cover
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSeparatedFor
      ((affineEtaleInclusion X).op ⋙
        (regularStructureSections X).localizationPresheaf ⋙ forget CommRingCat) R.arrows := by
  obtain ⟨n, V, f, he, hc, hf⟩ := affineEtaleTopology_finite_refinement hR
  have hF := (finiteFamily_localizationPresheaf_isSheafFor hweak V f hc).isSeparatedFor
  have hle : Presieve.ofArrows V f ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact hF _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

/-- The actual localization presheaf satisfies descent for every affine étale covering sieve. -/
theorem localizationPresheaf_isSheafFor_cover
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSheafFor
      ((affineEtaleInclusion X).op ⋙
        (regularStructureSections X).localizationPresheaf ⋙ forget CommRingCat) R.arrows := by
  let P := (affineEtaleInclusion X).op ⋙
    (regularStructureSections X).localizationPresheaf ⋙ forget CommRingCat
  obtain ⟨n, V, f, he, hc, hf⟩ := affineEtaleTopology_finite_refinement hR
  let F := Sieve.generate (Presieve.ofArrows V f)
  have hF : Presieve.IsSheafFor P F.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp
      (finiteFamily_localizationPresheaf_isSheafFor hweak V f hc)
  have hle : F.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux P hle hF
  intro W a ha
  exact localizationPresheaf_isSeparatedFor_cover hweak
    ((affineEtaleTopology X).pullback_stable a
      (affineEtaleSite.finiteFamily_mem_topology V f he hc))

end AffineLocalizationDescent

/-- Under the finite-component and weak-assassin hypotheses, localization already
is a sheaf on the affine étale subsite. -/
theorem affineEtale_localizationPresheaf_isSheaf
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) :
    Presheaf.IsSheaf (affineEtaleTopology X)
      ((affineEtaleInclusion X).op ⋙ (regularStructureSections X).localizationPresheaf) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro U R hR
  exact AffineLocalizationDescent.localizationPresheaf_isSheafFor_cover hweak hR


end AlgebraicGeometry.AlgebraicSpace
