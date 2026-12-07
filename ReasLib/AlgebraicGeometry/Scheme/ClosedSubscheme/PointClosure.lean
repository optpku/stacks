module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.StalkQuotient
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Length
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Reduced closures of points

This file provides the canonical reduced induced scheme structure on the
closure of a point and its functorial maps along scheme morphisms.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PointClosure

variable {X Y Z : Scheme.{u}}

/-- A component generic point of a scheme has no proper generalization, and conversely.
This characterization is independent of any finiteness hypothesis. -/
theorem mem_genericPoints_iff_forall_specializes (y : X) :
    y ∈ genericPoints X ↔ ∀ z : X, z ⤳ y → z = y := by
  constructor
  · intro hy z hzy
    apply (hzy.antisymm ?_).eq
    exact specializes_iff_closure_subset.mpr
      (hy.2 isIrreducible_singleton.closure hzy.closure_subset)
  · intro hy
    change Maximal IsIrreducible (closure ({y} : Set X))
    refine ⟨isIrreducible_singleton.closure, fun T hT hyT ↦ ?_⟩
    have hg := hT.isGenericPoint_genericPoint_closure
    have he := hy hT.genericPoint
      (hg.specializes (subset_closure (hyT (subset_closure (Set.mem_singleton y)))))
    have hc : closure T = closure ({y} : Set X) := by rw [← hg.def, he]
    exact subset_closure.trans_eq hc

/-- The prime of `𝒪_{X,x}` associated to a specified generalization of `x`.
It is the inverse image of the maximal ideal under the canonical specialization map. -/
def specializationPrime (x y : X) (h : y ⤳ x) : PrimeSpectrum (X.presheaf.stalk x) :=
  Spec.map (X.presheaf.stalkSpecializes h) (IsLocalRing.closedPoint (X.presheaf.stalk y))

/-- The prime associated to a generalization maps back to that very point. -/
@[simp]
theorem fromSpecStalk_specializationPrime (x y : X) (h : y ⤳ x) :
    X.fromSpecStalk x (specializationPrime x y h) = y := by
  change (Spec.map (X.presheaf.stalkSpecializes h) ≫ X.fromSpecStalk x)
    (IsLocalRing.closedPoint (X.presheaf.stalk y)) = y
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.fromSpecStalk_closedPoint]

/-- The point of `X` associated to a stalk prime always generalizes the base point. -/
theorem fromSpecStalk_specializes (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x p ⤳ x := by
  have h : X.fromSpecStalk x p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at h

/-- Minimal stalk primes are exactly the primes whose images are component generic points. -/
theorem fromSpecStalk_mem_genericPoints_iff (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.fromSpecStalk x p ∈ genericPoints X ↔
      p.asIdeal ∈ minimalPrimes (X.presheaf.stalk x) := by
  rw [mem_genericPoints_iff_forall_specializes, ← PrimeSpectrum.isMin_iff]
  constructor
  · intro hp q hq
    have he := hp (X.fromSpecStalk x q)
      (((PrimeSpectrum.le_iff_specializes q p).mp hq).map (X.fromSpecStalk x).continuous)
    have heq : q = p := (X.fromSpecStalk x).isEmbedding.injective he
    subst q
    exact le_rfl
  · intro hp y hy
    let q := specializationPrime x y (hy.trans (fromSpecStalk_specializes x p))
    have hq : q ⤳ p :=
      (X.fromSpecStalk x).isEmbedding.isInducing.specializes_iff.mp (by
        simpa only [q, fromSpecStalk_specializationPrime] using hy)
    have he : q = p := le_antisymm ((PrimeSpectrum.le_iff_specializes q p).mpr hq)
      (hp ((PrimeSpectrum.le_iff_specializes q p).mpr hq))
    simpa only [q, fromSpecStalk_specializationPrime] using
      congrArg (X.fromSpecStalk x) he

/-- Minimal primes of the local ring correspond canonically to the global component generic
points specializing to `x`. Both maps are explicit; no existence theorem selects a prime. -/
def stalkMinimalPrimesEquivGenerizations (x : X) :
    minimalPrimes (X.presheaf.stalk x) ≃ {η : genericPoints X // η.1 ⤳ x} where
  toFun p := ⟨⟨X.fromSpecStalk x ⟨p.1, p.2.isPrime⟩,
    (fromSpecStalk_mem_genericPoints_iff x _).mpr p.2⟩,
    fromSpecStalk_specializes x _⟩
  invFun η := ⟨(specializationPrime x η.1.1 η.2).asIdeal,
    (fromSpecStalk_mem_genericPoints_iff x _).mp (by
      rw [fromSpecStalk_specializationPrime]
      exact η.1.2)⟩
  left_inv p := by
    apply Subtype.ext
    change (specializationPrime x (X.fromSpecStalk x ⟨p.1, p.2.isPrime⟩)
      (fromSpecStalk_specializes x _)).asIdeal =
        (⟨p.1, p.2.isPrime⟩ : PrimeSpectrum (X.presheaf.stalk x)).asIdeal
    apply congrArg PrimeSpectrum.asIdeal
    apply (X.fromSpecStalk x).isEmbedding.injective
    exact fromSpecStalk_specializationPrime _ _ _
  right_inv η := by
    apply Subtype.ext
    apply Subtype.ext
    exact fromSpecStalk_specializationPrime _ _ _

/-- Minimal primes of a stalk correspond to the irreducible components containing its point.
The component/generic-point conversion is Mathlib's canonical equivalence for sober spaces. -/
def stalkMinimalPrimesEquivComponents (x : X) :
    minimalPrimes (X.presheaf.stalk x) ≃
      {C : irreducibleComponents X // x ∈ (C : Set X)} :=
  (stalkMinimalPrimesEquivGenerizations x).trans
    { toFun := fun η ↦ ⟨genericPoints.component η.1, η.2.mem_closure⟩
      invFun := fun C ↦ ⟨genericPoints.ofComponent C.1,
        (genericPoints.isGenericPoint_ofComponent C.1).specializes C.2⟩
      left_inv := fun η ↦ Subtype.ext (genericPoints.ofComponent_component η.1)
      right_inv := fun C ↦ Subtype.ext (genericPoints.component_ofComponent C.1) }

/-- The global point in the correspondence is the image under the canonical stalk-spectrum
map, so the equivalence can be used without unfolding its inverse. -/
@[simp]
theorem stalkMinimalPrimesEquivGenerizations_apply (x : X)
    (p : minimalPrimes (X.presheaf.stalk x)) :
    ((stalkMinimalPrimesEquivGenerizations x p).1 : X) =
      X.fromSpecStalk x ⟨p.1, p.2.isPrime⟩ := rfl

/-- The inverse correspondence is the actual inverse image of the generic-point maximal ideal
under specialization. -/
theorem stalkMinimalPrimesEquivGenerizations_symm_asIdeal (x : X)
    (η : {η : genericPoints X // η.1 ⤳ x}) :
    ((stalkMinimalPrimesEquivGenerizations x).symm η).1 =
      (IsLocalRing.maximalIdeal (X.presheaf.stalk η.1.1)).comap
        (X.presheaf.stalkSpecializes η.2).hom := rfl

/-- The component associated to a minimal stalk prime has the same global generic point as
the specialization version of the correspondence. -/
@[simp]
theorem stalkMinimalPrimesEquivComponents_genericPoint (x : X)
    (p : minimalPrimes (X.presheaf.stalk x)) :
    genericPoints.ofComponent (stalkMinimalPrimesEquivComponents x p).1 =
      (stalkMinimalPrimesEquivGenerizations x p).1 :=
  genericPoints.ofComponent_component _

/-- The stalk-spectrum map is flat: on an affine neighborhood it is a localization followed
by the affine open immersion. This statement does not require local Noetherianness. -/
theorem fromSpecStalk_flat (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
  letI := hU.isLocalization_stalk ⟨x, hxU⟩
  haveI : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    apply Flat.SpecMap_iff.mpr
    change (algebraMap Γ(X, U) (X.presheaf.stalk x)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  infer_instance

/-- The specified map on stalks of `Spec 𝒪_{X,x} → X` is an isomorphism.
Surjectivity comes from preimmersion; injectivity comes from faithful flatness of a flat
local homomorphism. -/
theorem fromSpecStalk_stalkMap_isIso (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    IsIso ((X.fromSpecStalk x).stalkMap p) := by
  letI := fromSpecStalk_flat x
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, (X.fromSpecStalk x).stalkMap_surjective p⟩
  algebraize [((X.fromSpecStalk x).stalkMap p).hom]
  have : Module.FaithfullyFlat
      (X.presheaf.stalk (X.fromSpecStalk x p))
      ((Spec (X.presheaf.stalk x)).presheaf.stalk p) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap (X.fromSpecStalk x) p) ((X.fromSpecStalk x).toLRSHom.prop p)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- The canonical double-localization comparison `(𝒪_{X,x})ₚ ≅ 𝒪_{X,η}` where
`η` is the image of `p`. It inverts only the specified, proved invertible stalk map. -/
def stalkLocalizationIso (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) :
    CommRingCat.of (Localization.AtPrime p.asIdeal) ≅
      X.presheaf.stalk (X.fromSpecStalk x p) := by
  letI := fromSpecStalk_stalkMap_isIso x p
  exact (StructureSheaf.stalkIso (X.presheaf.stalk x) p).toRingEquiv.toCommRingCatIso ≪≫
    (asIso ((X.fromSpecStalk x).stalkMap p)).symm

/-- The inverse comparison followed by the affine localization-to-stalk map is the specified
stalk map. This records which comparison the isomorphism represents. -/
@[simp, reassoc]
theorem stalkLocalizationIso_inv_stalkIso_hom (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    (stalkLocalizationIso x p).inv ≫
        (StructureSheaf.stalkIso (X.presheaf.stalk x) p).toRingEquiv.toCommRingCatIso.hom =
      (X.fromSpecStalk x).stalkMap p := by
  letI := fromSpecStalk_stalkMap_isIso x p
  change ((X.fromSpecStalk x).stalkMap p ≫
      (StructureSheaf.stalkIso (X.presheaf.stalk x) p).toRingEquiv.toCommRingCatIso.inv) ≫
        (StructureSheaf.stalkIso (X.presheaf.stalk x) p).toRingEquiv.toCommRingCatIso.hom = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun g ↦ (X.fromSpecStalk x).stalkMap p ≫ g)
      (StructureSheaf.stalkIso (X.presheaf.stalk x) p).toRingEquiv.toCommRingCatIso.inv_hom_id).trans
        (Category.comp_id _))

attribute [local instance] specializationOrder

/-- The closed subset given by the closure of a singleton point. -/
def closedSubset {X : Scheme.{u}} (x : X) : Closeds X :=
  .closure ({x} : Set X)

/-- The carrier of the closed subset associated to a point is its singleton closure. -/
theorem coe_closedSubset {X : Scheme.{u}} (x : X) :
    (closedSubset x : Set X) = closure ({x} : Set X) := rfl

/-- The canonical reduced induced scheme structure on the closure of a point. -/
noncomputable def reducedStructure {X : Scheme.{u}} (x : X) :
    ClosedSubschemeStructure (closedSubset x) :=
  ClosedSubschemeStructure.reduced (closedSubset x)

/-- The scheme with the reduced induced structure on the closure of a point. -/
noncomputable def scheme {X : Scheme.{u}} (x : X) : Scheme.{u} :=
  (reducedStructure x).subscheme

/-- The canonical closed immersion from the reduced point closure into the ambient scheme. -/
noncomputable def ι {X : Scheme.{u}} (x : X) : scheme x ⟶ X :=
  (reducedStructure x).ι

/-- The canonical inclusion of the reduced closure of a point is a closed immersion. -/
instance iota_isClosedImmersion {X : Scheme.{u}} (x : X) : IsClosedImmersion (ι x) :=
  inferInstanceAs (IsClosedImmersion (reducedStructure x).ideal.subschemeι)

/-- The range of the canonical immersion is the singleton closure. -/
theorem range_ι {X : Scheme.{u}} (x : X) :
    Set.range (ι x) = closure ({x} : Set X) :=
  IdealSheafData.range_vanishingIdeal_subschemeι (closedSubset x)

/-!  The following two declarations are deliberately stated for an arbitrary closed
immersion.  They are the low-level bridge used by component calculations: the scalar
action on the quotient is the actual stalk map of the immersion, rather than an
unrelated quotient-ring action. -/

noncomputable def stalkQuotientMap (Z : X.IdealSheafData) (z : Z.subscheme) :
    ModuleCat.of (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸ RingHom.ker (Z.subschemeι.stalkMap z).hom) ⟶
      (ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk z) (Z.subscheme.presheaf.stalk z)) :=
  ModuleCat.ofHom
    { toFun := (Z.subschemeι.stalkMap z).hom.kerLift
      map_add' := map_add _
      map_smul' := by
        intro r s
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
        change (Z.subschemeι.stalkMap z).hom.kerLift
            (Ideal.Quotient.mk _ (r * s)) =
          (Z.subschemeι.stalkMap z).hom r *
            (Z.subschemeι.stalkMap z).hom.kerLift (Ideal.Quotient.mk _ s)
        simp }

theorem stalkQuotientMap_isIso (Z : X.IdealSheafData) (z : Z.subscheme) :
    IsIso (stalkQuotientMap Z z) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(Z.subschemeι.stalkMap z).hom.kerLift_injective, ?_⟩
  intro s
  obtain ⟨r, rfl⟩ := Z.subschemeι.stalkMap_surjective z s
  exact ⟨Ideal.Quotient.mk _ r, rfl⟩

noncomputable def stalkQuotientIso (Z : X.IdealSheafData) (z : Z.subscheme) :
    ModuleCat.of (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸ RingHom.ker (Z.subschemeι.stalkMap z).hom) ≅
      (ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk z) (Z.subscheme.presheaf.stalk z)) := by
  letI := stalkQuotientMap_isIso Z z
  exact asIso (stalkQuotientMap Z z)

@[simp]
theorem stalkQuotientIso_hom_mk (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    (stalkQuotientIso Z z).hom (Ideal.Quotient.mk _ r) =
      Z.subschemeι.stalkMap z r := rfl

theorem stalkQuotientSpan_length_eq (Z : X.IdealSheafData) (z : Z.subscheme) :
    Module.length (X.presheaf.stalk (Z.subschemeι z))
        ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
          (ModuleCat.of (Z.subscheme.presheaf.stalk z) (Z.subscheme.presheaf.stalk z))) =
      Module.length (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸ RingHom.ker (Z.subschemeι.stalkMap z).hom) :=
  (stalkQuotientIso Z z).toLinearEquiv.length_eq.symm

/-- The kernel after quotienting the component stalk by the image of an ambient element.
The equality uses the actual surjective closed-immersion stalk homomorphism. -/
theorem stalkQuotientSpan_ker (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(Z.subschemeι.stalkMap z).hom r})).comp
      (Z.subschemeι.stalkMap z).hom) =
        RingHom.ker (Z.subschemeι.stalkMap z).hom ⊔ Ideal.span {r} := by
  rw [← RingHom.comap_ker, Ideal.mk_ker]
  have hmap : Ideal.span {(Z.subschemeι.stalkMap z).hom r} =
      (Ideal.span {r}).map (Z.subschemeι.stalkMap z).hom := by
    simp only [Ideal.map_span, Set.image_singleton]
  rw [hmap, Ideal.comap_map_of_surjective _ (Z.subschemeι.stalkMap_surjective z)]
  exact sup_comm _ _

/-- The specified quotient map, with scalars restricted along the actual stalk map. -/
noncomputable def stalkQuotientSpanMap (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    ModuleCat.of (X.presheaf.stalk (Z.subschemeι z))
      (X.presheaf.stalk (Z.subschemeι z) ⧸
        RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(Z.subschemeι.stalkMap z).hom r})).comp
          (Z.subschemeι.stalkMap z).hom)) ⟶
      (ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk z)
          (Z.subscheme.presheaf.stalk z ⧸ Ideal.span {(Z.subschemeι.stalkMap z).hom r})) := by
  let f := (Z.subschemeι.stalkMap z).hom
  let g := (Ideal.Quotient.mk (Ideal.span {f r})).comp f
  exact ModuleCat.ofHom
    { toFun := g.kerLift
      map_add' := map_add _
      map_smul' := by
        intro a b
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        change g.kerLift (Ideal.Quotient.mk _ (a * b)) =
          Ideal.Quotient.mk _ (f a) * g.kerLift (Ideal.Quotient.mk _ b)
        simp [g] }

theorem stalkQuotientSpanMap_isIso (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    IsIso (stalkQuotientSpanMap Z z r) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (((Ideal.Quotient.mk
    (Ideal.span {(Z.subschemeι.stalkMap z).hom r})).comp
      (Z.subschemeι.stalkMap z).hom).kerLift)
  refine ⟨RingHom.kerLift_injective _, ?_⟩
  intro s
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨a, rfl⟩ := Z.subschemeι.stalkMap_surjective z s
  exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- Quotienting the closed-subscheme stalk by an element is the same length calculation
as quotienting the ambient stalk by the actual kernel and that element. The left-hand
module uses restriction of scalars along the closed immersion, explicitly. -/
theorem stalkQuotientSpan_length_eq_sup (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    Module.length (X.presheaf.stalk (Z.subschemeι z))
      ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk z)
          (Z.subscheme.presheaf.stalk z ⧸ Ideal.span {(Z.subschemeι.stalkMap z).hom r}))) =
      Module.length (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸
          (RingHom.ker (Z.subschemeι.stalkMap z).hom ⊔ Ideal.span {r})) := by
  letI := stalkQuotientSpanMap_isIso Z z r
  have h := (asIso (stalkQuotientSpanMap Z z r)).toLinearEquiv.length_eq.symm
  rw [stalkQuotientSpan_ker] at h
  exact h

/-- The same comparison with length measured over the component's own local ring.
Surjectivity of the specified stalk map makes restriction of scalars preserve length. -/
theorem stalkQuotientSpan_length_eq_intrinsic (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    Module.length (Z.subscheme.presheaf.stalk z)
      (Z.subscheme.presheaf.stalk z ⧸ Ideal.span {(Z.subschemeι.stalkMap z).hom r}) =
      Module.length (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸
          (RingHom.ker (Z.subschemeι.stalkMap z).hom ⊔ Ideal.span {r})) := by
  letI := (Z.subschemeι.stalkMap z).hom.toAlgebra
  have h := Module.length_eq_of_surjective
    (S := X.presheaf.stalk (Z.subschemeι z)) (R := Z.subscheme.presheaf.stalk z)
    (M := Z.subscheme.presheaf.stalk z ⧸ Ideal.span {(Z.subschemeι.stalkMap z).hom r})
    (Z.subschemeι.stalkMap_surjective z)
  exact h.symm.trans (stalkQuotientSpan_length_eq_sup Z z r)

/-- A closed point-closure inclusion induces the canonical isomorphism on residue fields. -/
theorem iota_residueFieldMap_isIso (y : Y) (c : scheme y) :
    IsIso ((ι y).residueFieldMap c) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨RingHom.injective _, ?_⟩
  intro b
  obtain ⟨a, ha⟩ := (scheme y).residue_surjective c b
  obtain ⟨r, hr⟩ := (ι y).stalkMap_surjective c a
  refine ⟨Y.residue ((ι y) c) r, ?_⟩
  have h := congrArg (fun φ : Y.presheaf.stalk ((ι y) c) ⟶ (scheme y).residueField c ↦ φ r)
    (Scheme.residue_residueFieldMap (ι y) c)
  simpa only [CommRingCat.comp_apply, hr, ha] using h

/-- The residue-field point of the ambient scheme factors canonically through its
closed point closure. The inverse is of the specified residue-field map. -/
noncomputable def fromSpecResidueField (y : Y) (c : scheme y) :
    Spec (Y.residueField ((ι y) c)) ⟶ scheme y := by
  letI := iota_residueFieldMap_isIso y c
  exact Spec.map (inv ((ι y).residueFieldMap c)) ≫ (scheme y).fromSpecResidueField c

/-- The residue-field lift commutes with the point-closure inclusion. -/
@[reassoc]
theorem fromSpecResidueField_ι (y : Y) (c : scheme y) :
    fromSpecResidueField y c ≫ ι y = Y.fromSpecResidueField ((ι y) c) := by
  letI := iota_residueFieldMap_isIso y c
  dsimp only [fromSpecResidueField]
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc]
  simp

/-- At the point lying over the original point, the reduced point-closure stalk is a field. -/
theorem isField_stalk_of_iota_eq (y : Y) (c : scheme y) (hc : (ι y) c = y) :
    IsField ((scheme y).presheaf.stalk c) := by
  letI : IsReduced (scheme y) :=
    inferInstanceAs (IsReduced (IdealSheafData.vanishingIdeal (closedSubset y)).subscheme)
  have hclosure : closure ({c} : Set (scheme y)) = Set.univ := by
    rw [(ι y).isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hc]
    ext w
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rw [← range_ι y]
    exact ⟨w, rfl⟩
  apply isField_stalk_of_closure_mem_irreducibleComponents (scheme y) c
  refine ⟨isIrreducible_singleton.closure, fun T _ _ ↦ ?_⟩
  rw [hclosure]
  exact Set.subset_univ _

/-- The integral structure is a property of the specified reduced point closure;
no integral structure is assumed on the ambient scheme. -/
private theorem pointClosure_integral (y : X) : IsIntegral (scheme y) := by
  haveI : IsReduced (scheme y) :=
    inferInstanceAs (IsReduced (IdealSheafData.vanishingIdeal (closedSubset y)).subscheme)
  obtain ⟨d, hd⟩ : ∃ d : scheme y, (ι y) d = y := by
    apply (show y ∈ Set.range (ι y) from ?_)
    rw [range_ι]
    exact subset_closure (Set.mem_singleton y)
  have hclosure : closure ({d} : Set (scheme y)) = Set.univ := by
    rw [(ι y).isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hd]
    ext w
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rw [← range_ι y]
    exact ⟨w, rfl⟩
  haveI : IrreducibleSpace (scheme y) := (irreducibleSpace_def _).mpr (by
    change IsIrreducible (Set.univ : Set (scheme y))
    rw [← hclosure]
    exact isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced (scheme y)

private theorem integral_stalkSpecializes_injective {T : Scheme.{u}} [IsIntegral T]
    {a b : T} (h : a ⤳ b) : Function.Injective (T.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨U, hb, s, rfl⟩ := T.presheaf.exists_germ_eq t
  have ha := h.mem_open U.isOpen hb
  have hs : T.presheaf.germ U a ha s = 0 := by
    simpa only [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] using ht
  have hz : s = 0 := (germ_injective_of_isIntegral T a ha)
    (hs.trans (map_zero _).symm)
  rw [hz, map_zero]

/-- The actual closed-immersion stalk kernel at a point on a component is precisely
the minimal prime given by the explicit component correspondence. -/
theorem component_stalkMap_ker (C : irreducibleComponents X)
    (c : scheme (genericPoints.ofComponent C).1)
    (hc : (ι (genericPoints.ofComponent C).1) c ∈ (C : Set X)) :
    RingHom.ker ((ι (genericPoints.ofComponent C).1).stalkMap c).hom =
      ((stalkMinimalPrimesEquivComponents ((ι (genericPoints.ofComponent C).1) c)).symm
        ⟨C, hc⟩).1 := by
  let y : X := (genericPoints.ofComponent C).1
  let i := ι y
  let x : X := i c
  let p := (stalkMinimalPrimesEquivComponents x).symm ⟨C, hc⟩
  haveI : IsIntegral (scheme y) := pointClosure_integral y
  obtain ⟨d, hd⟩ : ∃ d : scheme y, i d = y := by
    change y ∈ Set.range (ι y)
    rw [range_ι]
    exact subset_closure (Set.mem_singleton y)
  have hgen : y ⤳ x := by
    apply specializes_iff_mem_closure.mpr
    rw [← range_ι y]
    exact ⟨c, rfl⟩
  have hs : d ⤳ c := i.isEmbedding.isInducing.specializes_iff.mp (by
    simpa only [hd] using hgen)
  have hk : RingHom.ker (i.stalkMap d).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (i d)) := by
    change (⊥ : Ideal ((scheme y).presheaf.stalk d)).comap (i.stalkMap d).hom = _
    rw [← IsLocalRing.isField_iff_maximalIdeal_eq.mp (isField_stalk_of_iota_eq y d hd)]
    exact IsLocalRing.maximalIdeal_comap _
  have hnat : ((scheme y).presheaf.stalkSpecializes hs).hom.comp (i.stalkMap c).hom =
      (i.stalkMap d).hom.comp
        (X.presheaf.stalkSpecializes (hs.map i.continuous)).hom :=
    (congrArg CommRingCat.Hom.hom (i.stalkSpecializes_stalkMap d c hs)).symm
  have he : RingHom.ker (i.stalkMap c).hom =
      (specializationPrime x (i d) (hs.map i.continuous)).asIdeal := by
    calc
      _ = RingHom.ker (((scheme y).presheaf.stalkSpecializes hs).hom.comp
          (i.stalkMap c).hom) :=
        (RingHom.ker_comp_of_injective _ (integral_stalkSpecializes_injective hs)).symm
      _ = _ := by rw [hnat, ← RingHom.comap_ker, hk]; rfl
  have hp : X.fromSpecStalk x ⟨p.1, p.2.isPrime⟩ = y := by
    change ((stalkMinimalPrimesEquivGenerizations x p).1 : X) = y
    rw [← stalkMinimalPrimesEquivComponents_genericPoint,
      (stalkMinimalPrimesEquivComponents x).apply_symm_apply]
  have hprime : specializationPrime x (i d) (hs.map i.continuous) =
      (⟨p.1, p.2.isPrime⟩ : PrimeSpectrum (X.presheaf.stalk x)) := by
    apply (X.fromSpecStalk x).isEmbedding.injective
    exact (fromSpecStalk_specializationPrime x (i d) _).trans (hd.trans hp.symm)
  exact he.trans (congrArg PrimeSpectrum.asIdeal hprime)

/-- The actual stalk quotient by the corresponding minimal prime. The only inverse
used here is that of the already proved invertible canonical quotient map. -/
noncomputable def component_stalkQuotientIso (C : irreducibleComponents X)
    (c : scheme (genericPoints.ofComponent C).1)
    (hc : (ι (genericPoints.ofComponent C).1) c ∈ (C : Set X)) :
    ModuleCat.of (X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c))
      (X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c) ⧸
        ((stalkMinimalPrimesEquivComponents ((ι (genericPoints.ofComponent C).1) c)).symm
          ⟨C, hc⟩).1) ≅
      (ModuleCat.restrictScalars ((ι (genericPoints.ofComponent C).1).stalkMap c).hom).obj
        (ModuleCat.of ((scheme (genericPoints.ofComponent C).1).presheaf.stalk c)
          ((scheme (genericPoints.ofComponent C).1).presheaf.stalk c)) :=
  (Ideal.quotientEquivAlgOfEq _ (component_stalkMap_ker C c hc).symm).toLinearEquiv.toModuleIso ≪≫
    stalkQuotientIso (reducedStructure (genericPoints.ofComponent C).1).ideal c

@[simp]
theorem component_stalkQuotientIso_hom_mk (C : irreducibleComponents X)
    (c : scheme (genericPoints.ofComponent C).1)
    (hc : (ι (genericPoints.ofComponent C).1) c ∈ (C : Set X))
    (r : X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c)) :
    (component_stalkQuotientIso C c hc).hom (Ideal.Quotient.mk _ r) =
      (ι (genericPoints.ofComponent C).1).stalkMap c r := rfl

/-- The component quotient length uses the actual closed immersion to specify scalars. -/
theorem component_stalkQuotientSpan_length_eq (C : irreducibleComponents X)
    (c : scheme (genericPoints.ofComponent C).1)
    (hc : (ι (genericPoints.ofComponent C).1) c ∈ (C : Set X))
    (r : X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c)) :
    Module.length ((scheme (genericPoints.ofComponent C).1).presheaf.stalk c)
      ((scheme (genericPoints.ofComponent C).1).presheaf.stalk c ⧸
        Ideal.span {((ι (genericPoints.ofComponent C).1).stalkMap c).hom r}) =
      Module.length (X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c))
        (X.presheaf.stalk ((ι (genericPoints.ofComponent C).1) c) ⧸
          (((stalkMinimalPrimesEquivComponents ((ι (genericPoints.ofComponent C).1) c)).symm
            ⟨C, hc⟩).1 ⊔ Ideal.span {r})) := by
  rw [← component_stalkMap_ker C c hc]
  exact stalkQuotientSpan_length_eq_intrinsic
    (reducedStructure (genericPoints.ofComponent C).1).ideal c r

set_option backward.isDefEq.respectTransparency false in
/-- On the inverse image of a reduced point closure, at a point mapping to the original
point, the kernel of the actual closed-immersion stalk map is the extended maximal ideal.
This local identification does not require flatness or a codimension hypothesis. -/
theorem comap_stalkMap_ker_of_eq (f : X ⟶ Y) (y : Y)
    (z : ((reducedStructure y).ideal.comap f).subscheme)
    (hz : f (((reducedStructure y).ideal.comap f).subschemeι z) = y) :
    RingHom.ker (((reducedStructure y).ideal.comap f).subschemeι.stalkMap z).hom =
      f.sourceStalkBaseMaximalIdeal (((reducedStructure y).ideal.comap f).subschemeι z) := by
  let I := (reducedStructure y).ideal
  let Z := I.comap f
  let i := Z.subschemeι
  let x := i z
  let q : Z.subscheme ⟶ scheme y :=
    IdealSheafData.subschemeMap Z I f (I.le_map_comap f)
  have hsq : q ≫ ι y = i ≫ f := IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hp : (ι y) (q z) = f x := by
    simpa only [Hom.comp_apply] using congrArg (fun g : Z.subscheme ⟶ Y ↦ g z) hsq
  let ρ : Spec (Y.residueField (f x)) ⟶ scheme y :=
    Spec.map (Y.residueFieldCongr hp).hom ≫ fromSpecResidueField y (q z)
  have hρ : ρ ≫ ι y = Y.fromSpecResidueField (f x) := by
    dsimp only [ρ]
    rw [Category.assoc, fromSpecResidueField_ι, Scheme.residueFieldCongr_fromSpecResidueField]
  let g : Spec (CommRingCat.of (f.sourceStalkQuotient x)) ⟶ Z.subscheme :=
    Limits.pullback.lift (f.fromSpecSourceStalkQuotient x)
      (f.fromSpecSourceStalkQuotientToSpecResidueField x ≫ ρ)
      (by
        change f.fromSpecSourceStalkQuotient x ≫ f =
          (f.fromSpecSourceStalkQuotientToSpecResidueField x ≫ ρ) ≫ ι y
        calc
          _ = f.fromSpecSourceStalkQuotientToSpecResidueField x ≫
              Y.fromSpecResidueField (f x) := f.fromSpecSourceStalkQuotient_fac x
          _ = f.fromSpecSourceStalkQuotientToSpecResidueField x ≫ (ρ ≫ ι y) :=
            congrArg (fun t ↦ f.fromSpecSourceStalkQuotientToSpecResidueField x ≫ t) hρ.symm
          _ = _ := (Category.assoc _ _ _).symm) ≫
        (I.comapIso f).inv
  have hg : g ≫ i = f.fromSpecSourceStalkQuotient x := by
    dsimp only [g, i, Z]
    rw [Category.assoc, IdealSheafData.comapIso_inv_subschemeι, Limits.pullback.lift_fst]
  have hgpt : g (IsLocalRing.closedPoint (f.sourceStalkQuotient x)) = z := by
    letI : IsLocalHom (Ideal.Quotient.mk (f.sourceStalkBaseMaximalIdeal x)) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    apply i.isEmbedding.injective
    rw [← Hom.comp_apply, hg]
    change X.fromSpecStalk x
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (f.sourceStalkBaseMaximalIdeal x)))
        (IsLocalRing.closedPoint (f.sourceStalkQuotient x))) = x
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  let ψ : Z.subscheme.presheaf.stalk z ⟶ CommRingCat.of (f.sourceStalkQuotient x) :=
    (Z.subscheme.presheaf.stalkCongr (.of_eq hgpt.symm)).hom ≫ Scheme.stalkClosedPointTo g
  have hψ : Spec.map ψ ≫ Z.subscheme.fromSpecStalk z = g := by
    simp only [ψ, Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk _
  have hquot : i.stalkMap z ≫ ψ =
      CommRingCat.ofHom (Ideal.Quotient.mk (f.sourceStalkBaseMaximalIdeal x)) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc, hψ]
    exact hg
  apply le_antisymm
  · intro a ha
    have hzero : ψ.hom ((i.stalkMap z).hom a) = 0 := by
      rw [show (i.stalkMap z).hom a = 0 from ha, map_zero]
    have h := congrArg (fun φ : X.presheaf.stalk x ⟶
      CommRingCat.of (f.sourceStalkQuotient x) ↦ φ a) hquot
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h.symm.trans hzero)
  · change f.sourceStalkBaseMaximalIdeal x ≤ RingHom.ker (i.stalkMap z).hom
    rw [Hom.sourceStalkBaseMaximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    let α : Y.presheaf.stalk (f x) ⟶ (scheme y).presheaf.stalk (q z) :=
      (Y.presheaf.stalkCongr (.of_eq hp.symm)).hom ≫ (ι y).stalkMap (q z)
    haveI : IsLocalHom α.hom := by
      let e := (Y.presheaf.stalkCongr (.of_eq hp.symm)).commRingCatIsoToRingEquiv
      haveI : IsLocalHom e.toRingHom := ⟨fun a ha ↦ by
        have h := ha.map e.symm.toMonoidHom
        simpa using h⟩
      change IsLocalHom (((ι y).stalkMap (q z)).hom.comp
        e.toRingHom)
      infer_instance
    have hfield := isField_stalk_of_iota_eq y (q z) (hp.trans hz)
    have hzero : α.hom a = 0 := by
      have hmem := IsLocalRing.map_maximalIdeal_le α.hom (Ideal.mem_map_of_mem _ ha)
      rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield] at hmem
      exact Ideal.mem_bot.mp hmem
    have hcomm : f.stalkMap x ≫ i.stalkMap z = α ≫ q.stalkMap z := by
      rw [← Hom.stalkMap_comp i f,
        Hom.stalkMap_congr_hom _ _ hsq.symm z, Hom.stalkMap_comp q (ι y)]
      rfl
    change (i.stalkMap z).hom ((f.stalkMap x).hom a) = 0
    calc
      _ = (q.stalkMap z).hom (α.hom a) :=
        congrArg (fun φ : Y.presheaf.stalk (f x) ⟶ Z.subscheme.presheaf.stalk z ↦ φ a) hcomm
      _ = 0 := by rw [hzero, map_zero]

/-- The support of the scheme-theoretic inverse image of a reduced point closure is
the inverse image of its singleton closure, rather than just the fiber over the point. -/
theorem mem_comap_support_iff (f : X ⟶ Y) (y : Y) (x : X) :
    x ∈ ((reducedStructure y).ideal.comap f).support ↔ y ⤳ f x := by
  rw [IdealSheafData.support_comap, (reducedStructure y).support_eq]
  change f x ∈ closure ({y} : Set Y) ↔ y ⤳ f x
  exact specializes_iff_mem_closure.symm

/-- In codimension at most one on the source and codimension one on the target,
flatness makes membership in the inverse-image support equivalent to lying over the point.
The codimension hypotheses are essential: this assertion is false for general point closures. -/
theorem mem_comap_support_iff_of_coheight (f : X ⟶ Y) [Flat f]
    (y : Y) (hy : Order.coheight y = 1) (x : X) (hx : Order.coheight x ≤ 1) :
    x ∈ ((reducedStructure y).ideal.comap f).support ↔ f x = y := by
  rw [mem_comap_support_iff]
  constructor
  · intro h
    by_contra hne
    obtain ⟨z, hxz, hfz⟩ := Flat.generalizingMap f h
    have hlt : x < z := lt_of_le_of_ne (show x ≤ z from hxz)
      (fun heq ↦ hne ((congrArg (fun w : X ↦ f w) heq).trans hfz))
    have hmax : IsMax z := Order.coheight_eq_zero.mp
      (Order.lt_one_iff.mp ((Order.coheight_le_coe_iff (n := 1)).mp hx z hlt))
    have hfmax : IsMax (f z) := by
      intro t ht
      obtain ⟨z', hzz', hfz'⟩ := Flat.generalizingMap f ht
      simpa only [hfz'] using f.continuous.specialization_monotone (hmax hzz')
    rw [hfz] at hfmax
    have := Order.coheight_eq_zero.mpr hfmax
    simp [hy] at this
  · rintro rfl
    exact le_rfl

/-- Every point of the inverse image that has ambient codimension at most one is
generic for an irreducible component, when the original point has codimension one and
the morphism is flat. No integrality, finite-type, or Noetherian hypothesis is needed. -/
theorem comap_mem_genericPoints_of_coheight (f : X ⟶ Y) [Flat f]
    (y : Y) (hy : Order.coheight y = 1)
    (z : ((reducedStructure y).ideal.comap f).subscheme)
    (hz : Order.coheight (((reducedStructure y).ideal.comap f).subschemeι z) ≤ 1) :
    z ∈ genericPoints ((reducedStructure y).ideal.comap f).subscheme := by
  let Z := (reducedStructure y).ideal.comap f
  have hsupport (w : Z.subscheme) : Z.subschemeι w ∈ Z.support := by
    change Z.subschemeι w ∈ (Z.support : Set X)
    rw [← Z.range_subschemeι]
    exact ⟨w, rfl⟩
  have hgeneralization (w : Z.subscheme) (hwz : w ⤳ z) : w = z := by
    by_contra hne
    have hlt : Z.subschemeι z < Z.subschemeι w :=
      lt_of_le_of_ne (show Z.subschemeι z ≤ Z.subschemeι w from
        hwz.map Z.subschemeι.continuous)
        (fun h ↦ hne (Z.subschemeι.isEmbedding.injective h.symm))
    have hzero : Order.coheight (Z.subschemeι w) = 0 :=
      Order.lt_one_iff.mp ((Order.coheight_le_coe_iff (n := 1)).mp hz _ hlt)
    have hmax : IsMax (Z.subschemeι w) := Order.coheight_eq_zero.mp hzero
    have hfmax : IsMax (f (Z.subschemeι w)) := by
      intro t ht
      obtain ⟨w', hww', hfw'⟩ := Flat.generalizingMap f ht
      simpa only [hfw'] using f.continuous.specialization_monotone (hmax hww')
    have hfy : f (Z.subschemeι w) = y :=
      (mem_comap_support_iff_of_coheight f y hy _ (by simp [hzero])).mp (hsupport w)
    rw [hfy] at hfmax
    have := Order.coheight_eq_zero.mpr hfmax
    simp [hy] at this
  change Maximal IsIrreducible (closure ({z} : Set Z.subscheme))
  refine ⟨isIrreducible_singleton.closure, fun T hT hzT ↦ ?_⟩
  have hgeneric := hT.isGenericPoint_genericPoint_closure
  have heq := hgeneralization hT.genericPoint
    (hgeneric.specializes (subset_closure (hzT (subset_closure (Set.mem_singleton z)))))
  have hc : closure T = closure ({z} : Set Z.subscheme) := by
    rw [← hgeneric.def, heq]
  exact subset_closure.trans_eq hc

/-- A point lying over the original codimension-one point lifts to a component
generic point of the inverse-image subscheme. -/
theorem exists_comap_genericPoint_of_eq (f : X ⟶ Y) [Flat f]
    (y : Y) (hy : Order.coheight y = 1) (x : X) (hx : Order.coheight x ≤ 1)
    (hxy : f x = y) :
    ∃ ξ : genericPoints ((reducedStructure y).ideal.comap f).subscheme,
      ((reducedStructure y).ideal.comap f).subschemeι ξ.1 = x := by
  let Z := (reducedStructure y).ideal.comap f
  have hsupport : x ∈ (Z.support : Set X) :=
    (mem_comap_support_iff_of_coheight f y hy x hx).mpr hxy
  rw [← Z.range_subschemeι] at hsupport
  obtain ⟨z, rfl⟩ := hsupport
  exact ⟨⟨z, comap_mem_genericPoints_of_coheight f y hy z hx⟩, rfl⟩

/-- The canonical reduced point-closure scheme is reduced. -/
instance scheme_isReduced {X : Scheme.{u}} (x : X) : IsReduced (scheme x) := sorry

/-- The canonical morphism between reduced point closures induced by a scheme morphism. -/
noncomputable def map (f : X ⟶ Y) (x : X) : scheme x ⟶ scheme (f x) :=
  IdealSheafData.subschemeMap
    (IdealSheafData.vanishingIdeal (closedSubset x))
    (IdealSheafData.vanishingIdeal (closedSubset (f x))) f <| by
      rw [IdealSheafData.map_vanishingIdeal]
      apply IdealSheafData.vanishingIdeal_antimono
      apply Closeds.closure_le.mpr
      simpa [closedSubset] using
        (image_closure_subset_closure_image (s := ({x} : Set X)) f.continuous)

/-- The map on reduced point closures commutes with the canonical immersions. -/
theorem map_ι (f : X ⟶ Y) (x : X) :
    map f x ≫ ι (f x) = ι x ≫ f := sorry

/-- The map on reduced point closures associated to an identity morphism is the identity. -/
theorem map_id (x : X) :
    map (𝟙 X) x = 𝟙 (scheme x) := sorry

/-- Maps on reduced point closures preserve composition. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    map (f ≫ g) x = map f x ≫ map g (f x) := sorry

/-- The map on reduced point closures with its target indexed by a specified image point. -/
noncomputable def mapOfEq (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    scheme x ⟶ scheme y :=
  map f x ≫ eqToHom (congrArg (fun z : Y ↦ scheme z) h)

/-- An equality-indexed map on reduced point closures commutes with the canonical immersions. -/
theorem mapOfEq_ι (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    mapOfEq f x y h ≫ ι y = ι x ≫ f := sorry

/-- The equality-indexed map associated to an identity morphism is the identity. -/
theorem mapOfEq_id (x : X) :
    mapOfEq (𝟙 X) x x rfl = 𝟙 (scheme x) := sorry

/-- Equality-indexed maps on reduced point closures preserve composition. -/
theorem mapOfEq_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (y : Y) (z : Z)
    (hxy : f x = y) (hyz : g y = z) :
    mapOfEq (f ≫ g) x z ((congrArg (fun w : Y ↦ g w) hxy).trans hyz) =
      mapOfEq f x y hxy ≫ mapOfEq g y z hyz := sorry

end AlgebraicGeometry.Scheme.PointClosure
