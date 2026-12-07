module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Punctured affine spaces

This file relates mathlib's relative affine-space model to the polynomial
prime-spectrum model, and owns the zero section and its open complement.
-/

@[expose] public section

open PrimeSpectrum CategoryTheory Opposite
open scoped AlgebraicGeometry PrimeSpectrum

noncomputable section

universe u v

namespace AlgebraicGeometry.PuncturedAffineSpace

section CoordinateModel

variable (ι : Type v) (k : Type u) [CommRing k]

/-- The polynomial coordinate ring of affine space with coordinate type `ι`. -/
@[stacks 01IL "polynomial coordinate ring", stacks 01JD "affine-space coordinate ring",
  stacks 01K8 "infinite affine-space coordinate ring", stacks 01KL "doubled-affine coordinate ring",
  stacks 01KX "punctured-projective coordinate ring"]
abbrev coordinateRing : Type (max u v) := MvPolynomial ι k

/-- The prime-spectrum coordinate model of affine space. -/
@[stacks 01IL "polynomial spectrum model", stacks 01JD "polynomial affine-space model",
  stacks 01K8 "infinite polynomial spectrum", stacks 01KL "doubled-affine underlying model",
  stacks 01KX "punctured projective-space source model"]
abbrev coordinateSpectrum : Scheme.{max u v} :=
  Spec (CommRingCat.of (coordinateRing ι k))

/-- The coordinate function indexed by `i`. -/
@[stacks 01IL "affine coordinate function", stacks 01JD "affine-space coordinate",
  stacks 01K8 "infinite affine-space coordinate", stacks 01KL "doubled-affine coordinate",
  stacks 01KX "punctured-projective coordinate"]
abbrev coordinate (i : ι) : coordinateRing ι k := MvPolynomial.X i

/-- Evaluation at the origin as a `k`-algebra homomorphism, sending every coordinate to zero. -/
@[stacks 01IL "affine-origin algebra map", stacks 01JD "zero-section evaluation algebra map",
  stacks 01K8 "origin evaluation algebra map", stacks 01KL "doubled-affine origin evaluation",
  stacks 01KX "punctured-origin evaluation"]
abbrev evalAtOriginAlgHom : coordinateRing ι k →ₐ[k] k :=
  MvPolynomial.eval₂AlgHom k (fun _ ↦ 0)

/-- The ring-hom view of evaluation at the origin. -/
@[stacks 01IL "affine-origin ring map", stacks 01JD "zero-section evaluation",
  stacks 01K8 "origin evaluation", stacks 01KL "doubled-affine origin evaluation",
  stacks 01KX "punctured-origin evaluation"]
abbrev evalAtOrigin : coordinateRing ι k →+* k :=
  (evalAtOriginAlgHom ι k).toRingHom

/-- The underlying ring homomorphism of the origin-evaluation algebra map is
`evalAtOrigin`. -/
@[simp, stacks 01IL "affine-origin algebra/ring map bridge",
  stacks 01JD "zero-section evaluation algebra/ring map bridge"]
theorem evalAtOriginAlgHom_toRingHom :
    (evalAtOriginAlgHom ι k).toRingHom = evalAtOrigin ι k := rfl

/-- Evaluation at the origin fixes coefficients from the base ring. -/
@[simp, stacks 01IL "affine-origin evaluation on coefficients",
  stacks 01JD "zero-section evaluation on coefficients"]
theorem evalAtOriginAlgHom_algebraMap (r : k) :
    evalAtOriginAlgHom ι k (algebraMap k (coordinateRing ι k) r) = r :=
  (evalAtOriginAlgHom ι k).commutes r

/-- Evaluation at the origin is surjective as a `k`-algebra homomorphism. -/
@[stacks 01IL "affine-origin algebra map is surjective",
  stacks 01JD "zero-section evaluation algebra map is surjective"]
theorem evalAtOriginAlgHom_surjective :
    Function.Surjective (evalAtOriginAlgHom ι k) := by
  intro r
  exact ⟨algebraMap k (coordinateRing ι k) r, evalAtOriginAlgHom_algebraMap ι k r⟩

/-- Evaluation at the origin is surjective. -/
@[stacks 01JD "zero-section evaluation is surjective",
  stacks 01K8 "origin evaluation is surjective"]
theorem evalAtOrigin_surjective :
    Function.Surjective (evalAtOrigin ι k) :=
  evalAtOriginAlgHom_surjective ι k

/-- Evaluation at the origin sends every coordinate function to zero. -/
@[simp, stacks 01JD "coordinates vanish at the zero section",
  stacks 01K8 "coordinates vanish at the origin"]
theorem evalAtOrigin_coordinate (i : ι) :
    evalAtOrigin ι k (coordinate ι k i) = 0 :=
  MvPolynomial.eval₂_X _ _ _

/-- The origin-evaluation algebra map sends every coordinate function to zero. -/
@[simp, stacks 01IL "coordinates vanish at the affine origin",
  stacks 01JD "coordinates vanish under the zero-section algebra map"]
theorem evalAtOriginAlgHom_coordinate (i : ι) :
    evalAtOriginAlgHom ι k (coordinate ι k i) = 0 :=
  evalAtOrigin_coordinate ι k i

/-- The ideal of polynomial functions vanishing at the origin. -/
@[stacks 01JD "zero-section ideal", stacks 01K8 "origin ideal", stacks 01KX "punctured origin ideal"]
def originIdeal : Ideal (coordinateRing ι k) :=
  RingHom.ker (evalAtOrigin ι k)

/-- A polynomial belongs to the origin ideal exactly when its value at the origin is zero. -/
@[simp, stacks 01IL "affine-origin ideal membership",
  stacks 01JD "zero-section ideal membership", stacks 01K8 "origin ideal membership"]
theorem mem_originIdeal_iff (p : coordinateRing ι k) :
    p ∈ originIdeal ι k ↔ evalAtOriginAlgHom ι k p = 0 := Iff.rfl

/-- Every coordinate function belongs to the origin ideal. -/
@[stacks 01JD "coordinates lie in the zero-section ideal",
  stacks 01K8 "coordinates lie in the origin ideal"]
theorem coordinate_mem_originIdeal (i : ι) :
    coordinate ι k i ∈ originIdeal ι k :=
  evalAtOrigin_coordinate ι k i

/-- The origin ideal is generated by all coordinate functions. -/
@[stacks 01JD "zero-section ideal generators", stacks 01K8 "origin ideal generators",
  stacks 01KL "doubled-affine ideal generators"]
theorem originIdeal_eq_span :
    originIdeal ι k =
      Ideal.span (Set.range (coordinate ι k) : Set (coordinateRing ι k)) := by
  let J : Ideal (coordinateRing ι k) := Ideal.span (Set.range (coordinate ι k))
  have hfactor : Ideal.Quotient.mk J =
      ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp (evalAtOrigin ι k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Ideal.Quotient.mk J (MvPolynomial.C r) =
        Ideal.Quotient.mk J (MvPolynomial.C (evalAtOriginAlgHom ι k (MvPolynomial.C r)))
      rw [show evalAtOriginAlgHom ι k (MvPolynomial.C r) = r from
        evalAtOriginAlgHom_algebraMap ι k r]
    · intro i
      change Ideal.Quotient.mk J (coordinate ι k i) =
        Ideal.Quotient.mk J (MvPolynomial.C (evalAtOrigin ι k (coordinate ι k i)))
      rw [evalAtOrigin_coordinate, map_zero, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      Ideal.Quotient.mk J p = Ideal.Quotient.mk J (MvPolynomial.C (evalAtOrigin ι k p)) :=
        RingHom.congr_fun hfactor p
      _ = 0 := by rw [show evalAtOrigin ι k p = 0 from hp, map_zero, map_zero]
  · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr (coordinate_mem_originIdeal ι k))

/-- The punctured open in the coordinate model, as the union of all coordinate basic opens. -/
@[stacks 01IL "coordinate punctured affine space", stacks 01JD "punctured affine-space overlap",
  stacks 01K8 "punctured infinite spectrum", stacks 01KL "punctured doubled-affine overlap",
  stacks 01KX "punctured projective-space source"]
def coordinatePuncturedOpen : (coordinateSpectrum ι k).Opens :=
  ⨆ i : ι, D(coordinate ι k i)

/-- Every coordinate basic open is contained in the punctured open. -/
@[stacks 01IL "coordinate basic open lies in the puncture",
  stacks 01K8 "coordinate basic open lies in the infinite puncture"]
theorem basicOpen_coordinate_le_coordinatePuncturedOpen (i : ι) :
    D(coordinate ι k i) ≤ coordinatePuncturedOpen ι k :=
  le_iSup (fun i : ι ↦ D(coordinate ι k i)) i

/-- In the coordinate model, the punctured open is the complement of the origin ideal's zero
locus. -/
@[stacks 01IL "coordinate puncture as a zero-locus complement",
  stacks 01K8 "puncture as the complement of the origin zero locus"]
theorem coordinatePuncturedOpen.coe_eq_compl_zeroLocus :
    (coordinatePuncturedOpen ι k : Set (coordinateSpectrum ι k)) =
      V((originIdeal ι k : Set (coordinateRing ι k)))ᶜ := by
  change (↑(⨆ i : ι, D(coordinate ι k i)) : Set (PrimeSpectrum (coordinateRing ι k))) = _
  rw [originIdeal_eq_span, PrimeSpectrum.zeroLocus_span]
  ext x
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion,
    Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, not_forall]
  rfl

end CoordinateModel

section CoordinateZeroSection

variable (ι : Type u) (k : Type u) [CommRing k]

/-- The structure morphism of the coordinate-spectrum model. -/
@[stacks 01IL "coordinate-spectrum structure morphism", stacks 01JD "affine-space structure morphism",
  stacks 01K8 "infinite affine-space structure morphism", stacks 01KL "doubled-affine structure morphism",
  stacks 01KX "punctured-projective structure morphism"]
noncomputable abbrev coordinateSpectrumToBase :
    coordinateSpectrum ι k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* coordinateRing ι k))

/-- The zero section of the coordinate-spectrum model. -/
@[stacks 01JD "coordinate zero section", stacks 01K8 "coordinate origin section",
  stacks 01KL "doubled-affine zero section", stacks 01KX "punctured-origin section"]
noncomputable abbrev coordinateZeroSection :
    Spec (CommRingCat.of k) ⟶ coordinateSpectrum ι k :=
  Spec.map (CommRingCat.ofHom (evalAtOrigin ι k))

/-- The coordinate-model zero section is a closed immersion. -/
@[stacks 01JD "coordinate zero section closed immersion", stacks 01K8 "origin section closed immersion",
  stacks 01KL "doubled-affine zero section closed immersion"]
instance coordinateZeroSection_isClosedImmersion :
    IsClosedImmersion (coordinateZeroSection ι k) :=
  IsClosedImmersion.spec_of_surjective _ (evalAtOrigin_surjective ι k)

/-- The coordinate-model zero section is a section of the structure morphism. -/
@[reassoc (attr := simp), stacks 01JD "coordinate zero section structure map",
  stacks 01K8 "origin section structure map", stacks 01KL "doubled-affine zero section structure map"]
theorem coordinateZeroSection_coordinateSpectrumToBase :
    coordinateZeroSection ι k ≫ coordinateSpectrumToBase ι k = 𝟙 _ := by
  rw [coordinateZeroSection, coordinateSpectrumToBase, ← Spec.map_comp, Spec.map_eq_id]
  ext r
  exact evalAtOriginAlgHom_algebraMap ι k r

/-- The zero section has image the zero locus of the coordinate ideal. -/
@[stacks 01JD "coordinate zero-section image", stacks 01K8 "origin-section image",
  stacks 01KL "doubled-affine zero-section image"]
theorem range_coordinateZeroSection :
    Set.range (coordinateZeroSection ι k).base =
      V((originIdeal ι k : Set (coordinateRing ι k))) :=
  range_comap_of_surjective _ _ (evalAtOrigin_surjective ι k)

/-- The coordinate-model punctured open is the complement of the zero-section image. -/
@[stacks 01IL "coordinate puncture complement", stacks 01JD "affine-space puncture complement",
  stacks 01K8 "infinite puncture complement", stacks 01KL "doubled-affine puncture complement"]
theorem coordinatePuncturedOpen.coe_eq_compl_range_coordinateZeroSection :
    (coordinatePuncturedOpen ι k : Set (coordinateSpectrum ι k)) =
      (Set.range (coordinateZeroSection ι k).base)ᶜ := by
  exact (coordinatePuncturedOpen.coe_eq_compl_zeroLocus ι k).trans
    (congrArg Set.compl (range_coordinateZeroSection ι k)).symm

end CoordinateZeroSection

section CoordinateOrigin

variable (ι : Type v) (k : Type u) [CommRing k] [IsDomain k]

/-- The origin point in the coordinate model, represented by the prime kernel of evaluation. -/
@[stacks 01IL "coordinate origin", stacks 01JD "coordinate affine-space origin",
  stacks 01K8 "coordinate infinite origin", stacks 01KL "coordinate doubled-affine origin"]
def coordinateOrigin : PrimeSpectrum (coordinateRing ι k) :=
  ⟨originIdeal ι k, RingHom.ker_isPrime (evalAtOrigin ι k)⟩

/-- The prime ideal underlying the coordinate-model origin is the origin ideal. -/
@[simp, stacks 01IL "coordinate origin ideal",
  stacks 01K8 "origin point ideal"]
theorem coordinateOrigin_asIdeal :
    (coordinateOrigin ι k).asIdeal = originIdeal ι k := rfl

end CoordinateOrigin

section CoordinateField

variable (ι : Type v) (k : Type u) [Field k]

/-- The ideal generated by all coordinate functions is the maximal ideal of the
origin over a field. -/
@[stacks 01K8 "maximal ideal of the origin", stacks 01KL "maximal ideal of the origin",
  instance]
theorem originIdeal_isMaximal : (originIdeal ι k).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (evalAtOrigin_surjective ι k)

/-- Over a field, the coordinate-model punctured open is the complement of its origin. -/
@[stacks 01K8 "coordinate puncture as the complement of the origin",
  stacks 01KL "coordinate puncture as the complement of the origin"]
theorem coordinatePuncturedOpen.coe_eq_compl_coordinateOrigin :
    (coordinatePuncturedOpen ι k : Set (coordinateSpectrum ι k)) =
      ({coordinateOrigin ι k} : Set (coordinateSpectrum ι k))ᶜ := by
  rw [coordinatePuncturedOpen.coe_eq_compl_zeroLocus, PrimeSpectrum.zeroLocus_eq_singleton]
  rfl

/-- In the coordinate model over a field, punctured-open membership means being nonzero. -/
@[simp, stacks 01K8 "coordinate puncture membership",
  stacks 01KL "coordinate puncture membership"]
theorem coordinatePuncturedOpen.mem_iff_ne_coordinateOrigin
    (x : coordinateSpectrum ι k) :
    x ∈ coordinatePuncturedOpen ι k ↔ x ≠ coordinateOrigin ι k := by
  rw [← SetLike.mem_coe, coordinatePuncturedOpen.coe_eq_compl_coordinateOrigin]
  rfl

end CoordinateField

section CanonicalModel

variable (ι : Type u) (k : Type u) [CommRing k]

/-- Affine space over `Spec(k)` in mathlib's canonical relative `AffineSpace` model. -/
@[stacks 01IL "relative affine-plane model", stacks 01JD "relative affine-space model",
  stacks 01K8 "relative infinite affine space", stacks 01KL "relative doubled-affine model",
  stacks 01KX "relative punctured-projective source"]
abbrev affineSpace : Scheme.{u} :=
  𝔸(ULift.{u} ι; Spec (CommRingCat.of k))

/-- The canonical structure morphism `𝔸^ι_k ⟶ Spec(k)`. -/
@[stacks 01IL "relative affine-space structure morphism", stacks 01JD "affine-space structure morphism",
  stacks 01K8 "infinite affine-space structure morphism", stacks 01KL "doubled-affine structure morphism",
  stacks 01KX "punctured-projective structure morphism"]
abbrev toBase : affineSpace ι k ⟶ Spec (CommRingCat.of k) :=
  affineSpace ι k ↘ Spec (CommRingCat.of k)

/-- The canonical comparison from relative affine space to its polynomial coordinate spectrum. -/
@[stacks 01IL "affine-space/polynomial-spectrum comparison", stacks 01JD "affine-space comparison",
  stacks 01K8 "infinite affine-space comparison", stacks 01KL "doubled-affine comparison",
  stacks 01KX "punctured-projective affine-space comparison"]
noncomputable def coordinateModelIso :
    affineSpace ι k ≅ coordinateSpectrum ι k :=
  AffineSpace.SpecIso (ULift.{u} ι) (CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso
      (MvPolynomial.renameEquiv k
        (Equiv.ulift : ULift.{u} ι ≃ ι)).symm.toRingEquiv.toCommRingCatIso.op

namespace coordinateModelIso

/-- The affine-space comparison respects the structure morphisms to `Spec(k)`. -/
@[reassoc, stacks 01IL "affine-space comparison over the base",
  stacks 01JD "affine-space comparison over the base"]
theorem hom_toBase :
    (coordinateModelIso ι k).hom ≫ coordinateSpectrumToBase ι k =
      toBase ι k := by
  apply (cancel_epi (coordinateModelIso ι k).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  simp only [coordinateModelIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
    Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc, toBase,
    AffineSpace.SpecIso_inv_over, coordinateSpectrumToBase, ← Spec.map_comp]
  congr 1
  ext r
  simp [MvPolynomial.renameEquiv_apply]

end coordinateModelIso

/-- The polynomial coordinate ring is canonically isomorphic to global sections of relative
affine space. -/
@[stacks 01IL "affine-space global-sections model", stacks 01JD "affine-space global-sections model",
  stacks 01K8 "infinite affine-space global sections", stacks 01KL "doubled-affine global sections",
  stacks 01KX "punctured-projective global sections"]
noncomputable def coordinateRingGlobalSectionsIso :
    CommRingCat.of (coordinateRing ι k) ≅ Scheme.Γ.obj (op (affineSpace ι k)) :=
  (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).symm ≪≫
    Scheme.Γ.mapIso (coordinateModelIso ι k).op

/-- The forward map of `coordinateRingGlobalSectionsIso`. -/
@[stacks 01IL "coordinate-to-global-sections map", stacks 01JD "affine-space coordinate-to-sections map",
  stacks 01K8 "infinite coordinate-to-sections map", stacks 01KL "doubled-affine coordinate-to-sections map"]
noncomputable abbrev coordinateRingToGlobalSections :
    CommRingCat.of (coordinateRing ι k) ⟶ Scheme.Γ.obj (op (affineSpace ι k)) :=
  (coordinateRingGlobalSectionsIso ι k).hom

/-- The `i`-th global coordinate section on canonical affine space. -/
@[stacks 01IL "global affine coordinate section", stacks 01JD "global affine-space coordinate section",
  stacks 01K8 "global infinite coordinate section", stacks 01KL "global doubled-affine coordinate section"]
noncomputable abbrev coordinateSection (i : ι) : Γ(affineSpace ι k, ⊤) :=
  coordinateRingToGlobalSections ι k (coordinate ι k i)

/-- Constants map through the affine-space structure morphism. -/
@[stacks 01IL "global-sections constants", stacks 01JD "affine-space constants",
  stacks 01K8 "infinite affine-space constants", stacks 01KL "doubled-affine constants"]
theorem coordinateRingToGlobalSections_C (r : k) :
    coordinateRingToGlobalSections ι k (MvPolynomial.C r) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Γ.map (toBase ι k).op) r := by
  have hn := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (MvPolynomial.C : k →+* coordinateRing ι k))
  have hc := congrArg (fun f : CommRingCat.of k ⟶
      Γ(coordinateSpectrum ι k, ⊤) ↦ f r) hn
  change (coordinateModelIso ι k).hom.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv (MvPolynomial.C r)) = _
  rw [show (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv (MvPolynomial.C r) =
    (coordinateSpectrumToBase ι k).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)
      from hc]
  change ((coordinateModelIso ι k).hom ≫ coordinateSpectrumToBase ι k).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r) = _
  rw [coordinateModelIso.hom_toBase]
  rfl

/-- The transported coordinate agrees with mathlib's affine-space coordinate. -/
@[stacks 01IL "affine coordinate comparison", stacks 01JD "affine-space coordinate comparison",
  stacks 01K8 "infinite coordinate comparison", stacks 01KL "doubled-affine coordinate comparison"]
theorem coordinateSection_eq_affineSpace_coord (i : ι) :
    coordinateSection ι k i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i) := by
  have hv : (coordinateModelIso ι k).inv.appTop
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
        (Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv (coordinate ι k i) := by
    change (Spec.map (MvPolynomial.renameEquiv k (Equiv.ulift :
      ULift.{u} ι ≃ ι)).toRingEquiv.toCommRingCatIso.hom).appTop
        ((AffineSpace.SpecIso (ULift.{u} ι) (CommRingCat.of k)).inv.appTop
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i))) = _
    rw [AffineSpace.SpecIso_inv_appTop_coord]
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    simp [coordinate, MvPolynomial.renameEquiv_apply]
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.Γ.map (coordinateModelIso ι k).inv.op)).1
  refine Eq.trans ?_ hv.symm
  change ((coordinateModelIso ι k).inv ≫ (coordinateModelIso ι k).hom).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv (coordinate ι k i)) = _
  rw [Iso.inv_hom_id]
  rfl

/-- The zero section of canonical relative affine space. -/
@[stacks 01JD "zero section", stacks 01K8 "origin zero section", stacks 01KL "doubled-affine zero section"]
noncomputable def zeroSection : Spec (CommRingCat.of k) ⟶ affineSpace ι k :=
  AffineSpace.homOfVector (𝟙 _) (fun _ ↦ 0)

namespace coordinateModelIso

/-- The comparison carries the canonical zero section to evaluation at the origin. -/
@[reassoc, stacks 01JD "zero section under the affine-space comparison"]
theorem zeroSection_hom :
    zeroSection ι k ≫ (coordinateModelIso ι k).hom =
      coordinateZeroSection ι k := by
  have happ {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
      (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) :=
    congrArg (fun g : R ⟶ Γ(Spec S, ⊤) ↦ g r) (Scheme.ΓSpecIso_inv_naturality f).symm
  have hz : coordinateZeroSection ι k ≫ (coordinateModelIso ι k).inv =
      zeroSection ι k := by
    apply AffineSpace.hom_ext
    · simp only [coordinateZeroSection, evalAtOrigin, evalAtOriginAlgHom,
        AlgHom.toRingHom_eq_coe, coordinateModelIso, MvPolynomial.renameEquiv_symm,
        Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, RingEquiv.toCommRingCatIso_inv,
        RingEquiv.symm_mk, AlgEquiv.toEquiv_eq_coe, AlgEquiv.symm_toEquiv_eq_symm,
        Equiv.symm_symm, Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc,
        AffineSpace.SpecIso_inv_over, ← Spec.map_comp, zeroSection,
        Scheme.Hom.isOver_iff, AffineSpace.homOfVector_over, CategoryTheory.over_def,
        comp_over, Spec.map_eq_id]
      ext a
      simp [MvPolynomial.renameEquiv_apply]
    · intro i
      simp only [coordinateModelIso, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv,
        Scheme.Spec_map, Quiver.Hom.unop_op, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, zeroSection, AffineSpace.homOfVector_appTop_coord]
      erw [AffineSpace.SpecIso_inv_appTop_coord]
      change (Spec.map (CommRingCat.ofHom (evalAtOrigin ι k))).appTop
        ((Spec.map (MvPolynomial.renameEquiv k (Equiv.ulift :
          ULift.{u} ι ≃ ι)).toRingEquiv.toCommRingCatIso.hom).appTop
            ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))) = 0
      rw [happ, happ]
      simp [MvPolynomial.renameEquiv_apply]
  rw [← hz, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end coordinateModelIso

/-- The canonical zero section is a section of the affine-space structure morphism. -/
@[reassoc (attr := simp), stacks 01JD "zero section is a section"]
theorem zeroSection_toBase : zeroSection ι k ≫ toBase ι k = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

/-- The zero section of affine space is a closed immersion. -/
@[stacks 01JD "affine-space zero section closed immersion", stacks 01K8 "origin section closed immersion",
  stacks 01KL "doubled-affine zero section closed immersion"]
instance zeroSection_isClosedImmersion :
    IsClosedImmersion (zeroSection ι k) := by
  have hz : zeroSection ι k = coordinateZeroSection ι k ≫ (coordinateModelIso ι k).inv := by
    rw [← coordinateModelIso.zeroSection_hom, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hz]
  infer_instance

/-- Punctured affine space in the canonical relative `AffineSpace` model. -/
@[stacks 01IL "punctured affine space", stacks 01JD "punctured affine-space overlap",
  stacks 01K8 "punctured infinite affine space", stacks 01KL "punctured doubled-affine overlap",
  stacks 01KX "punctured projective-space source"]
def puncturedOpen : (affineSpace ι k).Opens :=
  ⨆ i : ι, (affineSpace ι k).basicOpen (coordinateSection ι k i)

namespace coordinateModelIso

/-- The affine-space comparison pulls the coordinate puncture back to canonical punctured
affine space. -/
@[stacks 01IL "punctured affine-space transport", stacks 01JD "punctured affine-space transport",
  stacks 01K8 "punctured infinite-affine transport", stacks 01KL "doubled-affine overlap transport",
  stacks 01KX "punctured projective-space transport", simp]
theorem preimage_puncturedOpen :
    (coordinateModelIso ι k).hom ⁻¹ᵁ coordinatePuncturedOpen ι k =
      puncturedOpen ι k := by
  rw [coordinatePuncturedOpen, Scheme.Hom.preimage_iSup]
  apply iSup_congr
  intro i
  exact (congrArg (fun U : (coordinateSpectrum ι k).Opens ↦
      (coordinateModelIso ι k).hom ⁻¹ᵁ U)
    (basicOpen_eq_of_affine (R := CommRingCat.of (coordinateRing ι k))
      (coordinate ι k i)).symm).trans
    (Scheme.preimage_basicOpen_top (coordinateModelIso ι k).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv (coordinate ι k i)))

end coordinateModelIso

/-- Canonical punctured affine space is the complement of the zero-section image. -/
@[stacks 01IL "punctured affine-space zero-section complement",
  stacks 01K8 "punctured infinite zero-section complement",
  stacks 01KL "doubled-affine zero-section complement"]
theorem puncturedOpen.coe_eq_compl_range_zeroSection :
    (puncturedOpen ι k : Set (affineSpace ι k)) =
      (Set.range (zeroSection ι k).base)ᶜ := by
  ext p
  rw [← coordinateModelIso.preimage_puncturedOpen]
  change (coordinateModelIso ι k).hom p ∈
    (coordinatePuncturedOpen ι k : Set (coordinateSpectrum ι k)) ↔
      p ∉ Set.range (zeroSection ι k).base
  rw [coordinatePuncturedOpen.coe_eq_compl_range_coordinateZeroSection,
    ← coordinateModelIso.zeroSection_hom]
  change (coordinateModelIso ι k).hom p ∉
    Set.range (fun x ↦ (coordinateModelIso ι k).hom (zeroSection ι k x)) ↔ _
  constructor
  · intro hp ⟨x, hx⟩
    exact hp ⟨x, congrArg (fun p ↦ (coordinateModelIso ι k).hom p) hx⟩
  · intro hp ⟨x, hx⟩
    exact hp ⟨x, (coordinateModelIso ι k).hom.homeomorph.injective hx⟩

/-- The canonical map from the polynomial coordinate ring to global sections of punctured
affine space. -/
@[stacks 01IL "punctured-affine global-sections comparison"]
noncomputable abbrev globalSectionsComparison :
    CommRingCat.of (coordinateRing ι k) ⟶
      Scheme.Γ.obj (Opposite.op (puncturedOpen ι k).toScheme) :=
  coordinateRingToGlobalSections ι k ≫
    Scheme.Γ.map (puncturedOpen ι k).ι.op

end CanonicalModel

section AtLeastTwoCoordinates

variable (ι : Type u) (k : Type u) [CommRing k]

namespace globalSectionsComparison

set_option backward.isDefEq.respectTransparency false in
private theorem res_algebraMap {R : CommRingCat.{u}} {U V : (Spec R).Opens} (h : V ≤ U) (r : R) :
    (Spec R).presheaf.map (homOfLE h).op (algebraMap R Γ(Spec R, U) r) =
      algebraMap R Γ(Spec R, V) r := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the intersection with a regular principal open is injective. -/
private theorem basicOpen_res_injective {R : CommRingCat.{u}} (f r : R) (hr : IsRegular r) :
    Function.Injective ((Spec R).presheaf.map
      (homOfLE ((PrimeSpectrum.basicOpen_mul f r).trans_le inf_le_left)).op) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj
    (S := Γ(Spec R, PrimeSpectrum.basicOpen f)) (Submonoid.powers f) s
  have haa : algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen (f * r)) a = 0 := by
    rw [← res_algebraMap ((PrimeSpectrum.basicOpen_mul f r).trans_le inf_le_left) a,
      ← ha, map_mul, hs, zero_mul]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (f * r)) Γ(Spec R, PrimeSpectrum.basicOpen (f * r)) a).mp haa
  have hfa : f ^ m * a = 0 := (hr.pow m).left <| by
    simpa only [mul_pow, mul_zero, mul_left_comm, mul_assoc] using hm
  have ha0 : algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen f) a = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ a).mpr
      ⟨⟨f ^ m, m, rfl⟩, hfa⟩
  apply ((IsLocalization.Away.algebraMap_isUnit
    (S := Γ(Spec R, PrimeSpectrum.basicOpen f)) f).pow n).mul_left_inj.mp
  simpa only [← map_pow, zero_mul] using ha.trans ha0

set_option backward.isDefEq.respectTransparency false in
/-- Sections on an open containing a regular principal open are determined by that restriction. -/
private theorem open_res_injective {R : CommRingCat.{u}} (U : (Spec R).Opens) (r : R)
    (hr : IsRegular r) (hU : PrimeSpectrum.basicOpen r ≤ U) :
    Function.Injective ((Spec R).presheaf.map (homOfLE hU).op) := by
  intro s t hst
  apply Subtype.ext
  funext x
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hxg, hgU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open x.2 U.isOpen
  have hg : (Spec R).presheaf.map (homOfLE hgU).op s =
      (Spec R).presheaf.map (homOfLE hgU).op t := by
    apply basicOpen_res_injective g r hr
    change (Spec R).presheaf.map
      (homOfLE ((PrimeSpectrum.basicOpen_mul g r).trans_le inf_le_right)).op
        ((Spec R).presheaf.map (homOfLE hU).op s) = _
    rw [hst]
    rfl
  exact congrArg (fun z => z.1 ⟨x.1, hxg⟩) hg

set_option backward.isDefEq.respectTransparency false in
/-- Powers of distinct polynomial variables satisfy cancellation of divisibility over any base ring. -/
private theorem coordinate_pow_dvd_of_mul_eq {ι k : Type u} [CommRing k]
    (i j : ι) (hij : i ≠ j) (n m : ℕ) (a b : MvPolynomial ι k)
    (h : MvPolynomial.X j ^ m * a = MvPolynomial.X i ^ n * b) :
    MvPolynomial.X i ^ n ∣ a := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_one_dvd_iff_modMonomial_eq_zero]
  ext d
  by_cases hd : Finsupp.single i n ≤ d
  · simp [MvPolynomial.coeff_modMonomial_of_le a hd]
  · rw [MvPolynomial.coeff_modMonomial_of_not_le a hd, MvPolynomial.coeff_zero]
    have hd' : ¬ Finsupp.single i n ≤ Finsupp.single j m + d := by
      simpa [Finsupp.single_le_iff, hij, Ne.symm hij] using hd
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single j m + d)) h
    simpa [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul,
      MvPolynomial.coeff_monomial_mul', hd'] using hc

set_option backward.isDefEq.respectTransparency false in
/-- A regular pair with cancellation of power divisibility extends sections across its
common zero locus. -/
private theorem open_algebraMap_bijective (R : CommRingCat.{u})
    (U : (Spec R).Opens) (x y : R) (hx : IsRegular x) (hy : IsRegular y)
    (hdiv : ∀ (n m : ℕ) (a b : R), y ^ m * a = x ^ n * b → x ^ n ∣ a)
    (hi : PrimeSpectrum.basicOpen x ≤ U) (hj : PrimeSpectrum.basicOpen y ≤ U) :
    Function.Bijective (algebraMap R Γ(Spec R, U)) := by
  constructor
  · intro a b hab
    have hh := congrArg ((Spec R).presheaf.map (homOfLE hi).op) hab
    change algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen x) a =
      algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen x) b at hh
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers x) Γ(Spec R, PrimeSpectrum.basicOpen x)).mp hh
    exact (hx.pow n).left hn
  · intro s
    let sx := (Spec R).presheaf.map (homOfLE hi).op s
    let sy := (Spec R).presheaf.map (homOfLE hj).op s
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj
      (S := Γ(Spec R, PrimeSpectrum.basicOpen x)) (Submonoid.powers x) sx
    obtain ⟨⟨b, ⟨_, m, rfl⟩⟩, hb⟩ := IsLocalization.surj
      (S := Γ(Spec R, PrimeSpectrum.basicOpen y)) (Submonoid.powers y) sy
    let Z := Γ(Spec R, PrimeSpectrum.basicOpen (x * y))
    let rx := (Spec R).presheaf.map
      (homOfLE ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left)).op
    let ry := (Spec R).presheaf.map
      (homOfLE ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right)).op
    have ha' := congrArg rx ha
    have hb' := congrArg ry hb
    simp only [map_mul] at ha' hb'
    change rx sx * algebraMap R Z (x ^ n) = algebraMap R Z a at ha'
    change ry sy * algebraMap R Z (y ^ m) = algebraMap R Z b at hb'
    have hs : rx sx = ry sy := rfl
    have hab : algebraMap R Z (y ^ m * a) = algebraMap R Z (x ^ n * b) := by
      rw [map_mul, map_mul, ← ha', ← hb', ← hs]
      ring
    obtain ⟨⟨_, q, rfl⟩, hq⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (x * y)) Z).mp hab
    have hab' : y ^ m * a = x ^ n * b := ((hx.mul hy).pow q).left hq
    obtain ⟨p, hp⟩ := hdiv n m a b hab'
    refine ⟨p, ?_⟩
    apply open_res_injective U x hx hi
    change algebraMap R Γ(Spec R, PrimeSpectrum.basicOpen x) p = sx
    apply ((IsLocalization.Away.algebraMap_isUnit
      (S := Γ(Spec R, PrimeSpectrum.basicOpen x)) x).pow n).mul_left_inj.mp
    simpa only [← map_pow, ← map_mul, hp, mul_comm] using ha.symm

set_option backward.isDefEq.respectTransparency false in
/-- Two distinct coordinates imply that the punctured-affine global-sections comparison is
invertible. -/
@[stacks 01IL "global sections"]
theorem isIso_of_coordinates (i j : ι) (hij : i ≠ j) :
    IsIso (globalSectionsComparison ι k) := by
  let U := coordinatePuncturedOpen ι k
  let V := puncturedOpen ι k
  let e := coordinateModelIso ι k
  have hpre : e.hom ⁻¹ᵁ U = V := coordinateModelIso.preimage_puncturedOpen ι k
  have hb := open_algebraMap_bijective (CommRingCat.of (coordinateRing ι k)) U
    (coordinate ι k i) (coordinate ι k j) MvPolynomial.isRegular_X MvPolynomial.isRegular_X
    (coordinate_pow_dvd_of_mul_eq i j hij)
    (basicOpen_coordinate_le_coordinatePuncturedOpen ι k i)
    (basicOpen_coordinate_le_coordinatePuncturedOpen ι k j)
  haveI : IsIso ((Scheme.ΓSpecIso (CommRingCat.of (coordinateRing ι k))).inv ≫
      (coordinateSpectrum ι k).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  haveI : IsIso ((coordinateSpectrum ι k).presheaf.map
      (homOfLE (show U ≤ ⊤ from le_top)).op) :=
    (isIso_comp_left_iff (Scheme.ΓSpecIso
      (CommRingCat.of (coordinateRing ι k))).inv _).mp inferInstance
  haveI : IsIso (e.hom.appLE U V hpre.symm.le) := by
    change IsIso (e.hom.app U ≫ (affineSpace ι k).presheaf.map
      (eqToHom hpre.symm).op)
    infer_instance
  have hcomp : IsIso (e.hom.appTop ≫ (affineSpace ι k).presheaf.map
      (homOfLE (show V ≤ ⊤ from le_top)).op) := by
    change IsIso (e.hom.appLE ⊤ V le_top)
    rw [← e.hom.map_appLE hpre.symm.le
      (homOfLE (show U ≤ ⊤ from le_top)).op]
    infer_instance
  haveI : IsIso ((affineSpace ι k).presheaf.map
      (homOfLE (show V ≤ ⊤ from le_top)).op) :=
    (isIso_comp_left_iff e.hom.appTop _).mp hcomp
  have hi : IsIso (V.ι.appTop ≫ V.topIso.hom) := by
    have heq : V.ι.appTop ≫ V.topIso.hom =
        (affineSpace ι k).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op := by
      rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      congr 1
    rw [heq]
    infer_instance
  haveI : IsIso V.ι.appTop := (isIso_comp_right_iff _ V.topIso.hom).mp hi
  change IsIso (coordinateRingToGlobalSections ι k ≫ V.ι.appTop)
  infer_instance

/-- For a nontrivial coordinate family, restriction to punctured affine space preserves the
global coordinate ring. -/
@[stacks 01IL "global sections"]
theorem isIso [Nontrivial ι] :
    IsIso (globalSectionsComparison ι k) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact isIso_of_coordinates ι k i j hij

end globalSectionsComparison

end AtLeastTwoCoordinates

section CanonicalField

variable (ι : Type u) (k : Type u) [Field k]

/-- The origin point of canonical affine space over a field. -/
@[stacks 01IL "affine-plane origin", stacks 01JD "affine-space origin",
  stacks 01K8 "infinite affine-space origin", stacks 01KL "doubled-affine origin"]
noncomputable def origin : affineSpace ι k :=
  zeroSection ι k (IsLocalRing.closedPoint k)

namespace coordinateModelIso

/-- The affine-space comparison carries the geometric origin to the prime kernel of evaluation. -/
@[stacks 01IL "affine-space origin comparison", stacks 01JD "affine-space origin comparison",
  stacks 01K8 "infinite affine-space origin comparison",
  stacks 01KL "doubled-affine origin comparison"]
theorem hom_origin :
    (coordinateModelIso ι k).hom (origin ι k) =
      coordinateOrigin ι k := by
  change (zeroSection ι k ≫ (coordinateModelIso ι k).hom) (IsLocalRing.closedPoint k) = _
  rw [coordinateModelIso.zeroSection_hom]
  apply PrimeSpectrum.ext
  change Ideal.comap (evalAtOrigin ι k) (IsLocalRing.maximalIdeal k) = originIdeal ι k
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

end coordinateModelIso

/-- Over a field, canonical punctured affine space is the complement of the origin. -/
@[stacks 01K8 "puncture as the complement of the origin",
  stacks 01KL "puncture as the complement of the origin"]
theorem puncturedOpen.coe_eq_compl_origin :
    (puncturedOpen ι k : Set (affineSpace ι k)) =
      ({origin ι k} : Set (affineSpace ι k))ᶜ := by
  ext p
  rw [← coordinateModelIso.preimage_puncturedOpen]
  change (coordinateModelIso ι k).hom p ∈
    (coordinatePuncturedOpen ι k : Set (coordinateSpectrum ι k)) ↔ p ≠ origin ι k
  rw [coordinatePuncturedOpen.coe_eq_compl_coordinateOrigin]
  change (coordinateModelIso ι k).hom p ≠ coordinateOrigin ι k ↔ p ≠ origin ι k
  rw [← coordinateModelIso.hom_origin]
  exact not_congr (coordinateModelIso ι k).hom.homeomorph.injective.eq_iff

/-- A point lies in the punctured open exactly when it is not the origin. -/
@[simp, stacks 01IL "punctured affine-space origin membership",
  stacks 01K8 "punctured infinite origin membership",
  stacks 01KL "doubled-affine origin membership"]
theorem puncturedOpen.mem_iff_ne_origin (x : affineSpace ι k) :
    x ∈ puncturedOpen ι k ↔ x ≠ origin ι k := by
  rw [← SetLike.mem_coe, puncturedOpen.coe_eq_compl_origin]
  rfl

/-- With two distinct coordinates, punctured affine space over a field is not affine. -/
@[stacks 01IL "nonaffineness", stacks 01JD "punctured affine space is not affine"]
theorem puncturedOpen_not_isAffine_of_coordinates (i j : ι) (hij : i ≠ j) :
    ¬ IsAffine (puncturedOpen ι k).toScheme := by
  intro h
  letI := h
  letI := globalSectionsComparison.isIso_of_coordinates ι k i j hij
  haveI : IsIso (puncturedOpen ι k).ι.appTop :=
    (isIso_comp_left_iff (coordinateRingToGlobalSections ι k)
      (puncturedOpen ι k).ι.appTop).mp
      (globalSectionsComparison.isIso_of_coordinates ι k i j hij)
  haveI : IsIso ((puncturedOpen ι k).ι ≫ (affineSpace ι k).toSpecΓ) := by
    rw [Scheme.toSpecΓ_naturality]
    infer_instance
  haveI : IsIso (puncturedOpen ι k).ι :=
    IsIso.of_isIso_comp_right (puncturedOpen ι k).ι (affineSpace ι k).toSpecΓ
  obtain ⟨z, hz⟩ := (puncturedOpen ι k).ι.homeomorph.surjective (origin ι k)
  have hz' : origin ι k ∈ puncturedOpen ι k := by
    rw [← hz]
    exact z.property
  exact (puncturedOpen.mem_iff_ne_origin ι k _).mp hz' rfl

/-- A nontrivial coordinate family has nonaffine punctured affine space. -/
@[stacks 01IL "nonaffineness", stacks 01JD "punctured affine space is not affine"]
theorem puncturedOpen_not_isAffine [Nontrivial ι] :
    ¬ IsAffine (puncturedOpen ι k).toScheme := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact puncturedOpen_not_isAffine_of_coordinates ι k i j hij

/-- A chosen coordinate witnesses that the punctured affine open is not closed. -/
@[stacks 01KL "punctured affine open is not closed",
  stacks 0FXT "punctured affine line is not closed"]
theorem puncturedOpen_not_isClosed_of_coordinate (i : ι) :
    ¬ IsClosed (puncturedOpen ι k : Set (affineSpace ι k)) := by
  intro h
  let e := coordinateModelIso ι k
  let q : coordinateSpectrum ι k := ⟨⊥, Ideal.isPrime_bot⟩
  have hq : q ∈ coordinatePuncturedOpen ι k :=
    (basicOpen_coordinate_le_coordinatePuncturedOpen ι k i)
      (show coordinate ι k i ∉ q.asIdeal from MvPolynomial.X_ne_zero i)
  have hp : e.inv q ∈ puncturedOpen ι k := by
    rw [← coordinateModelIso.preimage_puncturedOpen]
    change e.hom (e.inv q) ∈ coordinatePuncturedOpen ι k
    have he : e.hom (e.inv q) = q := by
      change (e.inv ≫ e.hom) q = q
      rw [e.inv_hom_id]
      rfl
    rw [he]
    exact hq
  have hd := (puncturedOpen ι k).isOpen.dense ⟨e.inv q, hp⟩
  have hu : (puncturedOpen ι k : Set (affineSpace ι k)) = Set.univ :=
    h.closure_eq.symm.trans hd.closure_eq
  have ho : origin ι k ∈ puncturedOpen ι k := by
    change origin ι k ∈ (puncturedOpen ι k : Set (affineSpace ι k))
    rw [hu]
    trivial
  exact (puncturedOpen.mem_iff_ne_origin ι k _).mp ho rfl

end CanonicalField

end AlgebraicGeometry.PuncturedAffineSpace
