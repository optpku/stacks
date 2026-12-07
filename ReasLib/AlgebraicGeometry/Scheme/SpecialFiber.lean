module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Approximation
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponent.Multiplicity
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Special fibres as effective Cartier divisors

This file names the ideal sheaf, reduced components, and multiplicities of the closed fibre of
a scheme over a local ring.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The ideal-sheaf datum of the fibre over the closed point of a local base. -/
noncomputable def specialFiberIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) : X.IdealSheafData :=
  (f.fiberι (IsLocalRing.closedPoint R)).ker

/-- The special-fibre ideal is the kernel of its canonical immersion into the total space. -/
theorem specialFiberIdeal_def
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIdeal = (f.fiberι (IsLocalRing.closedPoint R)).ker := rfl

/-- The immersion of the fibre over the closed point of a local ring is closed. -/
instance instIsClosedImmersionSpecialFiber
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    IsClosedImmersion (f.fiberι (IsLocalRing.closedPoint R)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R)) :=
    isClosed_singleton_iff_isClosedImmersion.mp (IsLocalRing.isClosed_singleton_closedPoint R)
  exact MorphismProperty.pullback_fst _ _ inferInstance

/-- The subscheme cut out by the special-fibre ideal is canonically isomorphic to the fibre. -/
noncomputable def specialFiberIso
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIdeal.subscheme ≅ f.fiber (IsLocalRing.closedPoint R) :=
  (asIso (f.fiberι (IsLocalRing.closedPoint R)).toImage).symm

/-- The special-fibre isomorphism commutes with the immersions into the total space. -/
theorem specialFiberIso_hom_fiberι
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIso.hom ≫ f.fiberι (IsLocalRing.closedPoint R) =
      f.specialFiberIdeal.subschemeι := by
  change inv (f.fiberι (IsLocalRing.closedPoint R)).toImage ≫
      f.fiberι (IsLocalRing.closedPoint R) = _
  exact (IsIso.inv_comp_eq _).2 (f.fiberι (IsLocalRing.closedPoint R)).toImage_imageι.symm

/-- The kernel presentation of the special fibre agrees with the pullback of the maximal-ideal
datum from the local base. -/
theorem specialFiberIdeal_eq_comap_maximalIdeal
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) :
    f.specialFiberIdeal =
      (Scheme.idealSheafDataOfIdealOnSpec (IsLocalRing.maximalIdeal R)).comap f := by
  let p := IsLocalRing.closedPoint R
  letI : IsClosedImmersion ((Spec (CommRingCat.of R)).fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp
      (IsLocalRing.isClosed_singleton_closedPoint R)
  change (pullback.fst f ((Spec (CommRingCat.of R)).fromSpecResidueField p)).ker = _
  rw [IdealSheafData.ker_fst_of_isClosedImmersion]
  congr 1
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Scheme.Hom.ker_comp_of_isIso, Scheme.ker_of_isAffine]
  apply congrArg IdealSheafData.ofIdealTop
  ext x
  change (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))).appTop.hom x = 0 ↔
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x ∈ IsLocalRing.maximalIdeal R
  rw [← map_eq_zero_iff (Scheme.ΓSpecIso (CommRingCat.of p.asIdeal.ResidueField)).hom.hom
    (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of p.asIdeal.ResidueField)).hom).injective]
  change ((Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of p.asIdeal.ResidueField)).hom).hom x = 0 ↔ _
  rw [Scheme.ΓSpecIso_naturality]
  exact Ideal.algebraMap_residueField_eq_zero

/-- A reduced irreducible component of the special fibre, regarded as an ideal-sheaf datum on
the total space. -/
noncomputable def specialFiberComponent
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    X.IdealSheafData :=
  (IdealSheafData.vanishingIdeal
    ((f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentClosed i)).map
      (f.fiberι (IsLocalRing.closedPoint R))

/-- A special-fibre component is the ambient image of the canonical reduced component of the
scheme-theoretic fibre. -/
theorem specialFiberComponent_def
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    f.specialFiberComponent i =
      (IdealSheafData.vanishingIdeal
        ((f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentClosed i)).map
          (f.fiberι (IsLocalRing.closedPoint R)) := rfl

/-- A finite-type special fibre over a discrete valuation ring is Noetherian. -/
instance instIsNoetherianSpecialFiber
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [FiniteType f] :
    IsNoetherian (f.fiber (IsLocalRing.closedPoint R)) := by
  let g := f.fiberToSpecResidueField (IsLocalRing.closedPoint R)
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of R)).fromSpecResidueField (IsLocalRing.closedPoint R)) :=
    isClosed_singleton_iff_isClosedImmersion.mp
      (IsLocalRing.isClosed_singleton_closedPoint R)
  letI : QuasiCompact g := by
    dsimp [g]
    infer_instance
  letI : LocallyOfFiniteType g := by
    dsimp [g]
    exact MorphismProperty.pullback_snd _ _ inferInstance
  letI : IsLocallyNoetherian (f.fiber (IsLocalRing.closedPoint R)) :=
    LocallyOfFiniteType.isLocallyNoetherian g
  letI : CompactSpace (f.fiber (IsLocalRing.closedPoint R)) := by
    unfold Scheme.Hom.fiber
    exact QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd _ _)
  exact { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

/-- The irreducible components of a finite-type special fibre over a discrete valuation ring
form a finite type. -/
instance instFiniteSpecialFiberComponents
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [FiniteType f] :
    Finite (irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) := by
  letI : Fintype (irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :=
    Set.Finite.fintype (finite_irreducibleComponents_of_isNoetherian)
  infer_instance

/-- The finitely supported vector of multiplicities of the irreducible components of the
special fibre. -/
noncomputable def specialFiberMultiplicities
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [FiniteType f] :
    irreducibleComponents (f.fiber (IsLocalRing.closedPoint R)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentMultiplicity i

/-- Each entry of the special-fibre multiplicity vector is the multiplicity of that
irreducible component. -/
theorem specialFiberMultiplicities_apply
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [FiniteType f]
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    f.specialFiberMultiplicities i =
      (f.fiber (IsLocalRing.closedPoint R)).irreducibleComponentMultiplicity i := by
  rfl

/-- Flatness over a discrete valuation ring makes the special fibre an effective Cartier
divisor. -/
instance instIsEffectiveCartierDivisorSpecialFiber
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    IsEffectiveCartierDivisor (f.fiberι (IsLocalRing.closedPoint R)) := sorry

/-- Replacing the source of a scheme morphism by an isomorphic scheme preserves its kernel
ideal subobject in the ambient structure sheaf. -/
theorem kernelIdealSubobject_comp_iso
    {Z Z' X : Scheme.{u}} (i : Z ⟶ X) (e : Z' ≅ Z) :
    (e.hom ≫ i).kernelIdealSubobject = i.kernelIdealSubobject := by
  let a := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  let b := SheafOfModules.unitToPushforwardObjUnit (e.hom ≫ i).toRingCatSheafHom
  change kernelSubobject b = kernelSubobject a
  apply le_antisymm
  · apply le_kernelSubobject
    ext U x
    have hx := congrArg (fun k => k.val.app U x) (kernelSubobject_arrow_comp b)
    change (e.hom ≫ i).app U.unop
      (((kernelSubobject b).arrow).val.app U x) = 0 at hx
    change i.app U.unop (((kernelSubobject b).arrow).val.app U x) = 0
    rw [Scheme.Hom.comp_app] at hx
    exact (map_eq_zero_iff _
      (ConcreteCategory.bijective_of_isIso
        (e.hom.app (i ⁻¹ᵁ U.unop))).injective).mp hx
  · apply le_kernelSubobject
    ext U x
    have hx := congrArg (fun k => k.val.app U x) (kernelSubobject_arrow_comp a)
    change i.app U.unop (((kernelSubobject a).arrow).val.app U x) = 0 at hx
    change (e.hom ≫ i).app U.unop
      (((kernelSubobject a).arrow).val.app U x) = 0
    rw [Scheme.Hom.comp_app]
    change e.hom.app (i ⁻¹ᵁ U.unop)
      (i.app U.unop (((kernelSubobject a).arrow).val.app U x)) = 0
    rw [hx, map_zero]

/-- The ideal-sheaf presentation of a flat special fibre is an effective Cartier divisor. -/
instance instIsEffectiveCartierDivisorSpecialFiberIdeal
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    IsEffectiveCartierDivisor f.specialFiberIdeal.subschemeι := by
  refine { toIsClosedImmersion := inferInstance, invertibleIdealSheaf := ?_ }
  have hker : f.specialFiberIdeal.subschemeι.kernelIdealSubobject =
      (f.fiberι (IsLocalRing.closedPoint R)).kernelIdealSubobject := by
    rw [← f.specialFiberIso_hom_fiberι]
    exact kernelIdealSubobject_comp_iso _ _
  change Scheme.Modules.Invertible
    (Subobject.underlying.obj f.specialFiberIdeal.subschemeι.kernelIdealSubobject)
  rw [hker]
  exact IsEffectiveCartierDivisor.invertibleIdealSheaf

/-- On a regular finite-type flat model, every reduced irreducible component of the special
fibre is an effective Cartier divisor. -/
instance instIsEffectiveCartierDivisorSpecialFiberComponent
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Flat f] [FiniteType f] [Scheme.Regular X]
    (i : irreducibleComponents (f.fiber (IsLocalRing.closedPoint R))) :
    IsEffectiveCartierDivisor (f.specialFiberComponent i).subschemeι := sorry

/-- The special fibre is the multiplicity-weighted sum of its reduced irreducible components. -/
theorem specialFiber_eq_weightedSum_of_regularModel
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Flat f] [FiniteType f] [Scheme.Regular X] :
    f.specialFiberIdeal =
      IdealSheafData.effectiveCartierDivisorWeightedSum
        f.specialFiberMultiplicities f.specialFiberComponent := sorry

/-- The invertible sheaf associated to the special fibre of a flat model is isomorphic to the
structure sheaf. -/
theorem specialFiberAssociatedSheaf_isIsomorphic
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    IsIsomorphic f.specialFiberIdeal.associatedSheaf
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) := sorry

end AlgebraicGeometry.Scheme.Hom
