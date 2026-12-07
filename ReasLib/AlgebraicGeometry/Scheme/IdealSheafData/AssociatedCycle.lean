module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Noetherian.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.GenericPointLength
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension
public import ReasLib.RingTheory.LocalRing.Length.Fiber
public import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Associated cycles of closed subschemes

This file defines the multiplicities of the irreducible components of a closed subscheme and
the cycle obtained by summing the components of a fixed dimension with those multiplicities.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The canonical map from the quotient of an ambient stalk by the kernel of the
closed-immersion stalk map. The target retains restriction of scalars along that actual map. -/
noncomputable def subschemeStalkQuotientMap (Z : X.IdealSheafData) (z : Z.subscheme) :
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

/-- The specified quotient map is bijective, by surjectivity of the actual
closed-immersion stalk map. -/
theorem subschemeStalkQuotientMap_isIso (Z : X.IdealSheafData) (z : Z.subscheme) :
    IsIso (subschemeStalkQuotientMap Z z) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(Z.subschemeι.stalkMap z).hom.kerLift_injective, ?_⟩
  intro s
  obtain ⟨r, rfl⟩ := Z.subschemeι.stalkMap_surjective z s
  exact ⟨Ideal.Quotient.mk _ r, rfl⟩

/-- The stalk quotient identification for a closed subscheme, with its actual
ambient-stalk scalar action. Its forward map is the canonical kernel quotient map. -/
noncomputable def subschemeStalkQuotientIso (Z : X.IdealSheafData) (z : Z.subscheme) :
    ModuleCat.of (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸ RingHom.ker (Z.subschemeι.stalkMap z).hom) ≅
      (ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk z) (Z.subscheme.presheaf.stalk z)) := by
  letI := subschemeStalkQuotientMap_isIso Z z
  exact asIso (subschemeStalkQuotientMap Z z)

/-- On residue classes, the quotient identification is the original stalk map. -/
@[simp]
theorem subschemeStalkQuotientIso_hom_mk (Z : X.IdealSheafData) (z : Z.subscheme)
    (r : X.presheaf.stalk (Z.subschemeι z)) :
    (subschemeStalkQuotientIso Z z).hom (Ideal.Quotient.mk _ r) =
      Z.subschemeι.stalkMap z r := rfl

/-- Stalk length can be computed using the quotient by the kernel of the actual
closed-immersion stalk map, without choosing an unrelated scalar action. -/
theorem subschemeStalk_length_eq_quotient (Z : X.IdealSheafData) (z : Z.subscheme) :
    Module.length (X.presheaf.stalk (Z.subschemeι z))
        ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap z).hom).obj
          (ModuleCat.of (Z.subscheme.presheaf.stalk z) (Z.subscheme.presheaf.stalk z))) =
      Module.length (X.presheaf.stalk (Z.subschemeι z))
        (X.presheaf.stalk (Z.subschemeι z) ⧸ RingHom.ker (Z.subschemeι.stalkMap z).hom) :=
  (subschemeStalkQuotientIso Z z).toLinearEquiv.length_eq.symm

/-- The inverse-image point-closure stalk is the closed-fiber quotient as a module
over the ambient stalk, using restriction of scalars along the actual immersion stalk map.
No flatness or codimension hypothesis is needed for this identification. -/
noncomputable def comapPointClosureStalkIso {Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (z : ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hz : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) = y) :
    ModuleCat.of
        (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z))
        (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z)) ≅
      (ModuleCat.restrictScalars
        (((PointClosure.reducedStructure y).ideal.comap f).subschemeι.stalkMap z).hom).obj
        (ModuleCat.of
          (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk z)
          (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk z)) :=
  (Ideal.quotientEquivAlgOfEq _
    (PointClosure.comap_stalkMap_ker_of_eq f y z hz).symm).toLinearEquiv.toModuleIso ≪≫
      subschemeStalkQuotientIso _ z

/-- The closed-fiber quotient identification sends the class of a germ to its image
under the specified closed-immersion stalk map. -/
@[simp]
theorem comapPointClosureStalkIso_hom_mk {Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (z : ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hz : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) = y)
    (a : X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z)) :
    (comapPointClosureStalkIso f y z hz).hom (Ideal.Quotient.mk _ a) =
      ((PointClosure.reducedStructure y).ideal.comap f).subschemeι.stalkMap z a := by
  change (subschemeStalkQuotientIso _ z).hom
    (Ideal.quotientEquivAlgOfEq _
      (PointClosure.comap_stalkMap_ker_of_eq f y z hz).symm (Ideal.Quotient.mk _ a)) = _
  rw [Ideal.quotientEquivAlgOfEq_mk, subschemeStalkQuotientIso_hom_mk]

/-- The ambient-module length of an inverse-image point-closure stalk is exactly
the closed-fiber quotient length at a point lying over the original point. -/
theorem comapPointClosureStalk_length_eq_quotient {Y : Scheme.{u}}
    (f : X ⟶ Y) (y : Y)
    (z : ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hz : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) = y) :
    Module.length
        (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z))
        ((ModuleCat.restrictScalars
          (((PointClosure.reducedStructure y).ideal.comap f).subschemeι.stalkMap z).hom).obj
          (ModuleCat.of
            (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk z)
            (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk z))) =
      Module.length
        (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z))
        (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z)) :=
  (comapPointClosureStalkIso f y z hz).toLinearEquiv.length_eq.symm

/-- The quotient lengths attached to two successive flat stalk maps multiply to
the quotient length attached to their composite.  The points are explicit, so
the three rings and the actual stalk maps used by `sourceStalkQuotient` are
visible in the statement. -/
theorem sourceStalkQuotient_length_mul_eq_composite
    {Y W : Scheme.{u}} (f : X ⟶ Y) (g : W ⟶ X) (y : Y) (x : X) (w : W)
    (hfx : f x = y) (hgx : g w = x) [Flat f] [Flat g] :
    Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x) *
        Module.length (W.presheaf.stalk w) (g.sourceStalkQuotient w) =
      Module.length (W.presheaf.stalk w) ((g ≫ f).sourceStalkQuotient w) := by
  subst x
  let A := Y.presheaf.stalk (f (g w))
  let B := X.presheaf.stalk (g w)
  let C := W.presheaf.stalk w
  letI : Algebra A B := (f.stalkMap (g w)).hom.toAlgebra
  letI : Algebra B C := (g.stalkMap w).hom.toAlgebra
  letI : Algebra A C := ((g ≫ f).stalkMap w).hom.toAlgebra
  letI : IsScalarTower A B C := by
    apply IsScalarTower.of_algebraMap_eq'
    ext a
    change ((g ≫ f).stalkMap w).hom a =
      (g.stalkMap w).hom ((f.stalkMap (g w)).hom a)
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  letI : IsLocalHom (algebraMap A B) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (g w)).hom)
  letI : IsLocalHom (algebraMap B C) :=
    inferInstanceAs (IsLocalHom (g.stalkMap w).hom)
  letI : Module.Flat A B := AlgebraicGeometry.Flat.stalkMap f (g w)
  letI : Module.Flat B C := AlgebraicGeometry.Flat.stalkMap g w
  have h := IsLocalRing.length_quotient_mul_quotient_eq_composite
    (A := A) (B := B) (C := C)
  change Module.length B (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) *
      Module.length C (C ⧸ (IsLocalRing.maximalIdeal B).map (algebraMap B C)) =
      Module.length C (C ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A C))
  exact h

/-- Natural-valued quotient multiplicativity. `ENat.toNat_mul` is unconditional;
finiteness for generic-point multiplicities is established separately below. -/
theorem sourceStalkQuotient_toNat_mul_eq_composite
    {Y W : Scheme.{u}} (f : X ⟶ Y) (g : W ⟶ X) (y : Y) (x : X) (w : W)
    (hfx : f x = y) (hgx : g w = x) [Flat f] [Flat g] :
    (Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x)).toNat *
        (Module.length (W.presheaf.stalk w) (g.sourceStalkQuotient w)).toNat =
      (Module.length (W.presheaf.stalk w) ((g ≫ f).sourceStalkQuotient w)).toNat := by
  rw [← ENat.toNat_mul,
    sourceStalkQuotient_length_mul_eq_composite f g y x w hfx hgx]

/-- The multiplicity of a component of a closed subscheme is the length of its stalk as a
module over the ambient stalk. -/
noncomputable def componentMultiplicity [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) : ℕ :=
  (Module.length (X.presheaf.stalk (Z.subschemeι ξ.1))
    ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap ξ.1).hom).obj
      (ModuleCat.of (Z.subscheme.presheaf.stalk ξ.1)
        (Z.subscheme.presheaf.stalk ξ.1)))).toNat

/-- The ambient-stalk length used in a component multiplicity is finite. -/
theorem componentMultiplicity_length_lt_top [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (ξ : genericPoints Z.subscheme) :
    Module.length (X.presheaf.stalk (Z.subschemeι ξ.1))
      ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap ξ.1).hom).obj
        (ModuleCat.of (Z.subscheme.presheaf.stalk ξ.1)
          (Z.subscheme.presheaf.stalk ξ.1))) < ⊤ := by
  let K := Z.subscheme.presheaf.stalk ξ.1
  let R := X.presheaf.stalk (Z.subschemeι ξ.1)
  let φ : R →+* K := (Z.subschemeι.stalkMap ξ.1).hom
  let M := (ModuleCat.restrictScalars φ).obj (ModuleCat.of K K)
  have hdim : ringKrullDim K = 0 :=
    (Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero ξ.1).mp ξ.2
  letI : Ring.KrullDimLE 0 K := Ring.krullDimLE_iff.mpr (by simpa [hdim])
  letI : IsArtinianRing K := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  letI : RingHomSurjective φ := ⟨Z.subschemeι.stalkMap_surjective ξ.1⟩
  let l : M →ₛₗ[φ] K :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heq : Module.length R M = Module.length K K := by
    rw [Module.length, Module.length, WithBot.unbot_inj,
      Order.krullDim_eq_of_orderIso
        (Submodule.orderIsoMapComapOfBijective l Function.bijective_id)]
  change Module.length R M < ⊤
  rw [heq]
  exact Module.length_ne_top.lt_top

/-- The natural-valued component multiplicity coerces to the corresponding ambient-stalk
module length. -/
theorem componentMultiplicity_eq_length [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) :
    (componentMultiplicity Z ξ : ℕ∞) =
      Module.length (X.presheaf.stalk (Z.subschemeι ξ.1))
        ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap ξ.1).hom).obj
          (ModuleCat.of (Z.subscheme.presheaf.stalk ξ.1)
            (Z.subscheme.presheaf.stalk ξ.1))) := by
  exact ENat.coe_toNat (ne_top_of_lt (componentMultiplicity_length_lt_top Z ξ))

/-- A reduced closed subscheme has multiplicity one at each of its generic points. -/
theorem componentMultiplicity_eq_one_of_isReduced [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) [IsReduced Z.subscheme]
    (ξ : genericPoints Z.subscheme) : componentMultiplicity Z ξ = 1 := by
  let K := Z.subscheme.presheaf.stalk ξ.1
  let R := X.presheaf.stalk (Z.subschemeι ξ.1)
  let φ : R →+* K := (Z.subschemeι.stalkMap ξ.1).hom
  let M := (ModuleCat.restrictScalars φ).obj (ModuleCat.of K K)
  have hf : IsField K :=
    isField_stalk_of_closure_mem_irreducibleComponents Z.subscheme ξ.1 ξ.2
  letI := hf.toField
  letI : RingHomSurjective φ := ⟨Z.subschemeι.stalkMap_surjective ξ.1⟩
  let l : M →ₛₗ[φ] K :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  haveI : IsSimpleModule R M :=
    (l.isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance
  change (Module.length R M).toNat = 1
  rw [Module.length_eq_one]
  rfl

/-- The singleton algebraic cycle of a component, weighted by its multiplicity in the closed
subscheme. -/
noncomputable def componentCycle [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) : AlgebraicCycle X ℤ :=
  @Function.locallyFinsuppWithin.single X _ ℤ (Classical.decEq X) _
    (Z.subschemeι ξ.1) (componentMultiplicity Z ξ : ℤ)

/-- The component cycle is supported at its ambient generic point and has the component
multiplicity there. -/
theorem componentCycle_apply [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (ξ : genericPoints Z.subscheme) (x : X) :
    componentCycle Z ξ x =
      @ite ℤ (x = Z.subschemeι ξ.1) (Classical.propDecidable _)
        (componentMultiplicity Z ξ : ℤ) 0 := by
  classical
  simp only [componentCycle, Function.locallyFinsuppWithin.single_apply]

/-- The pointwise sum of the dimension-`k` component cycles has locally finite support. -/
theorem associatedCycleLocallyFiniteSupport [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (d : X → ℤ) (k : ℤ) :
    LocallyFiniteSupport (fun x : X ↦
      ∑ᶠ ξ : genericPoints Z.subscheme,
        @ite ℤ (d (Z.subschemeι ξ.1) = k) (Classical.propDecidable _)
          (componentCycle Z ξ x) 0) := sorry

/-- The underlying associated cycle is supported in dimension `k`. -/
theorem associatedCycle_mem_dimensionSubgroup [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (d : X → ℤ) (k : ℤ) :
    ({ toFun := fun x ↦ ∑ᶠ ξ : genericPoints Z.subscheme,
          @ite ℤ (d (Z.subschemeι ξ.1) = k) (Classical.propDecidable _)
            (componentCycle Z ξ x) 0
       supportWithinDomain' := Set.subset_univ _
       supportLocallyFiniteWithinDomain' :=
         fun x _ ↦ associatedCycleLocallyFiniteSupport Z d k x } :
      AlgebraicCycle X ℤ) ∈ AlgebraicCycle.dimensionSubgroup d k := sorry

/-- The multiplicity-weighted degree-`k` cycle associated to a closed subscheme. -/
noncomputable def associatedCycle [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (d : X → ℤ) (k : ℤ) : AlgebraicGeometry.CycleGroup X d k :=
  ⟨{ toFun := fun x ↦ ∑ᶠ ξ : genericPoints Z.subscheme,
        @ite ℤ (d (Z.subschemeι ξ.1) = k) (Classical.propDecidable _)
          (componentCycle Z ξ x) 0
     supportWithinDomain' := Set.subset_univ _
     supportLocallyFiniteWithinDomain' :=
       fun x _ ↦ associatedCycleLocallyFiniteSupport Z d k x },
    associatedCycle_mem_dimensionSubgroup Z d k⟩

/-- Coefficients of the associated cycle are the pointwise finite sum of the multiplicity-weighted
dimension-`k` component cycles. -/
theorem associatedCycle_apply [IsLocallyNoetherian X] (Z : X.IdealSheafData)
    (d : X → ℤ) (k : ℤ) (x : X) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) x =
      ∑ᶠ ξ : genericPoints Z.subscheme,
        @ite ℤ (d (Z.subschemeι ξ.1) = k) (Classical.propDecidable _)
          (componentCycle Z ξ x) 0 := rfl

/-- At a generic point, only its own component contributes to the coefficient. -/
theorem associatedCycle_apply_genericPoint [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (d : X → ℤ) (k : ℤ)
    (ξ : genericPoints Z.subscheme) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) (Z.subschemeι ξ.1) =
      if d (Z.subschemeι ξ.1) = k then (componentMultiplicity Z ξ : ℤ) else 0 := by
  classical
  rw [associatedCycle_apply]
  rw [finsum_eq_single _ ξ]
  · simp [componentCycle_apply]
  · intro η hη
    have hne : Z.subschemeι ξ.1 ≠ Z.subschemeι η.1 := by
      intro h
      exact hη (Subtype.ext (Z.subschemeι.isEmbedding.injective h).symm)
    simp [componentCycle_apply, hne]

/-- In the selected dimension, a generic-point coefficient is the integer-valued
ambient-stalk length. Finiteness is supplied by `componentMultiplicity_length_lt_top`. -/
theorem associatedCycle_apply_genericPoint_of_dimension [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (d : X → ℤ) (k : ℤ)
    (ξ : genericPoints Z.subscheme) (h : d (Z.subschemeι ξ.1) = k) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) (Z.subschemeι ξ.1) =
      ((Module.length (X.presheaf.stalk (Z.subschemeι ξ.1))
        ((ModuleCat.restrictScalars (Z.subschemeι.stalkMap ξ.1).hom).obj
          (ModuleCat.of (Z.subscheme.presheaf.stalk ξ.1)
            (Z.subscheme.presheaf.stalk ξ.1)))).toNat : ℤ) := by
  rw [associatedCycle_apply_genericPoint, if_pos h]
  rfl

/-- Coefficients outside the selected dimension vanish. -/
theorem associatedCycle_apply_eq_zero_of_dimension_ne [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (d : X → ℤ) (k : ℤ) (x : X) (h : d x ≠ k) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) x = 0 := by
  classical
  rw [associatedCycle_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro ξ
  by_cases hx : x = Z.subschemeι ξ.1
  · simp [componentCycle_apply, ← hx, h]
  · simp [componentCycle_apply, hx]

/-- Points which are not images of generic points of the closed subscheme have
zero coefficient, even when they are generic points of the ambient scheme. -/
theorem associatedCycle_apply_eq_zero_of_not_genericPoint [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (d : X → ℤ) (k : ℤ) (x : X)
    (h : ¬ ∃ ξ : genericPoints Z.subscheme, Z.subschemeι ξ.1 = x) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) x = 0 := by
  classical
  rw [associatedCycle_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro ξ
  have hx : x ≠ Z.subschemeι ξ.1 := fun hx ↦ h ⟨ξ, hx.symm⟩
  simp [componentCycle_apply, hx]

/-- A point outside the closed-subscheme support has zero associated-cycle coefficient. -/
theorem associatedCycle_apply_eq_zero_of_not_mem_support [IsLocallyNoetherian X]
    (Z : X.IdealSheafData) (d : X → ℤ) (k : ℤ) (x : X) (hx : x ∉ Z.support) :
    (associatedCycle Z d k : AlgebraicCycle X ℤ) x = 0 := by
  apply associatedCycle_apply_eq_zero_of_not_genericPoint
  rintro ⟨ξ, rfl⟩
  apply hx
  change Z.subschemeι ξ.1 ∈ (Z.support : Set X)
  rw [← Z.range_subschemeι]
  exact ⟨ξ.1, rfl⟩

/-- For flat inverse images of codimension-one point closures, a point of ambient
codimension at most one contributes only if it maps to the specified point. -/
theorem associatedCycle_comap_pointClosure_eq_zero_of_ne [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y) (hy : Order.coheight y = 1)
    (d : X → ℤ) (k : ℤ) (x : X) (hx : Order.coheight x ≤ 1) (hne : f x ≠ y) :
    (associatedCycle ((PointClosure.reducedStructure y).ideal.comap f) d k :
      AlgebraicCycle X ℤ) x = 0 := by
  apply associatedCycle_apply_eq_zero_of_not_mem_support
  exact fun h ↦ hne ((PointClosure.mem_comap_support_iff_of_coheight f y hy x hx).mp h)

/-- A point of ambient codimension at most one in a flat inverse image of a
codimension-one point closure is a component generic point. Its coefficient is the
closed-fiber quotient length. -/
theorem associatedCycle_comap_pointClosure_apply_of_coheight [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y) (hy : Order.coheight y = 1)
    (d : X → ℤ) (k : ℤ) (z : ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hz : Order.coheight (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) ≤ 1)
    (hd : d (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) = k) :
    (associatedCycle ((PointClosure.reducedStructure y).ideal.comap f) d k :
      AlgebraicCycle X ℤ) (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z) =
      ((Module.length
        (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z))
        (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι z))
        ).toNat : ℤ) := by
  have hsupport :
      ((PointClosure.reducedStructure y).ideal.comap f).subschemeι z ∈
        (((PointClosure.reducedStructure y).ideal.comap f).support : Set X) := by
    rw [← IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hfy := (PointClosure.mem_comap_support_iff_of_coheight f y hy _ hz).mp hsupport
  rw [associatedCycle_apply_genericPoint_of_dimension _ d k
    ⟨z, PointClosure.comap_mem_genericPoints_of_coheight f y hy z hz⟩ hd,
    comapPointClosureStalk_length_eq_quotient f y z hfy]

/-- The component multiplicity in a point-closure inverse image is the length
of the actual closed-fiber quotient whenever the component lies over the original point. -/
theorem componentMultiplicity_comap_pointClosure_eq_length [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (ξ : genericPoints ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hξ : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) = y) :
    (componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap f) ξ : ℕ∞) =
      Module.length
        (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1))
        (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)) := by
  rw [componentMultiplicity_eq_length, comapPointClosureStalk_length_eq_quotient f y ξ.1 hξ]

/-- At any actual component generic point over the original point, the closed-fiber
quotient has finite length. There is no ambient codimension restriction. -/
theorem comap_pointClosure_generic_quotient_length_lt_top [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (ξ : genericPoints ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
    (hξ : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) = y) :
    Module.length
      (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1))
      (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1))
        < ⊤ := by
  rw [← comapPointClosureStalk_length_eq_quotient f y ξ.1 hξ]
  exact componentMultiplicity_length_lt_top _ ξ

section PointClosureTower

variable {Y W : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian W]
variable (f : X ⟶ Y) (g : W ⟶ X) [Flat f] [Flat g] (y : Y)
variable (ξ : genericPoints ((PointClosure.reducedStructure y).ideal.comap f).subscheme)
variable (ω : genericPoints ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subscheme)
variable (hξ : f (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) = y) (hω : g (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) = (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1))

include hξ hω

/-- The two actual component generic points supply all three finite lengths,
including the composite quotient. No length equality or finiteness is an input. -/
theorem comap_pointClosure_tower_quotient_lengths_lt_top :
    Module.length (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)) (f.sourceStalkQuotient (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)) < ⊤ ∧
    Module.length (W.presheaf.stalk (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) (g.sourceStalkQuotient (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) < ⊤ ∧
    Module.length (W.presheaf.stalk (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) ((g ≫ f).sourceStalkQuotient (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) < ⊤ := by
  have hf := comap_pointClosure_generic_quotient_length_lt_top f y ξ hξ
  have hg := comap_pointClosure_generic_quotient_length_lt_top g (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) ω hω
  refine ⟨hf, hg, ?_⟩
  rw [← sourceStalkQuotient_length_mul_eq_composite f g y (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) hξ hω]
  exact (WithTop.mul_ne_top (ne_top_of_lt hf) (ne_top_of_lt hg)).lt_top

/-- Inverse-image stalk lengths for two component generic points multiply to the
composite inverse-image stalk length. Each scalar action is restriction along the
specified closed immersion. The comparisons are the canonical
`comapPointClosureStalkIso`, whose map on germs is the immersion stalk map. -/
theorem comap_pointClosure_tower_stalk_length_mul
    (z : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme) (hz : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z = (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) :
    Module.length (X.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1))
      ((ModuleCat.restrictScalars (((PointClosure.reducedStructure y).ideal.comap f).subschemeι.stalkMap ξ.1).hom).obj
        (ModuleCat.of (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk ξ.1) (((PointClosure.reducedStructure y).ideal.comap f).subscheme.presheaf.stalk ξ.1))) *
    Module.length (W.presheaf.stalk (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1))
      ((ModuleCat.restrictScalars (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι.stalkMap ω.1).hom).obj
        (ModuleCat.of (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subscheme.presheaf.stalk ω.1) (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subscheme.presheaf.stalk ω.1))) =
    Module.length (W.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z))
      ((ModuleCat.restrictScalars (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme.presheaf.stalk z) (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme.presheaf.stalk z))) := by
  have hcomp : (g ≫ f) (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z) = y := by
    change f (g (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z)) = y
    rw [hz, hω, hξ]
  rw [comapPointClosureStalk_length_eq_quotient f y ξ.1 hξ,
    comapPointClosureStalk_length_eq_quotient g (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) ω.1 hω,
    comapPointClosureStalk_length_eq_quotient (g ≫ f) y z hcomp, hz]
  exact sourceStalkQuotient_length_mul_eq_composite f g y (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) hξ hω

/-- The composite subscheme stalk is finite even without assuming that its lift
is generic: finiteness follows from the two actual generic points and flatness. -/
theorem comap_pointClosure_tower_stalk_length_lt_top
    (z : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme) (hz : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z = (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) :
    Module.length (W.presheaf.stalk (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι z))
      ((ModuleCat.restrictScalars (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι.stalkMap z).hom).obj
        (ModuleCat.of (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme.presheaf.stalk z) (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme.presheaf.stalk z))) < ⊤ := by
  rw [← comap_pointClosure_tower_stalk_length_mul f g y ξ ω hξ hω z hz]
  exact (WithTop.mul_ne_top
    (ne_top_of_lt (componentMultiplicity_length_lt_top ((PointClosure.reducedStructure y).ideal.comap f) ξ))
    (ne_top_of_lt (componentMultiplicity_length_lt_top ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) ω))).lt_top

/-- Natural multiplicities at the two actual generic points compute the composite
closed-fiber length; the preceding theorem separately certifies its finiteness. -/
theorem comap_pointClosure_tower_multiplicity_mul :
    componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap f) ξ * componentMultiplicity ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) ω =
      (Module.length (W.presheaf.stalk (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) ((g ≫ f).sourceStalkQuotient (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1))).toNat := by
  have hf := componentMultiplicity_comap_pointClosure_eq_length f y ξ hξ
  have hg := componentMultiplicity_comap_pointClosure_eq_length g (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) ω hω
  have hf' := congrArg ENat.toNat hf
  have hg' := congrArg ENat.toNat hg
  simp only [ENat.toNat_coe] at hf' hg'
  rw [hf', hg']
  exact sourceStalkQuotient_toNat_mul_eq_composite f g y (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) hξ hω

/-- If the composite point is supplied as a component generic point, the same
comparison is precisely multiplication of the three component multiplicities. -/
theorem comap_pointClosure_tower_componentMultiplicity_mul
    (η : genericPoints ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme) (hη : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι η.1 = (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1)) :
    componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap f) ξ * componentMultiplicity ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) ω =
      componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)) η := by
  change (_ * _) = (Module.length _ _).toNat
  rw [← comap_pointClosure_tower_stalk_length_mul f g y ξ ω hξ hω η.1 hη,
    ENat.toNat_mul]
  rfl

/-- Pointwise associated-cycle coefficients at the three actual generic points.
Dimension functions enter only through the displayed degree tests. -/
theorem comap_pointClosure_tower_associatedCycle_coeff_mul
    (η : genericPoints ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subscheme) (hη : ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι η.1 = (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1))
    (dX : X → ℤ) (dW : W → ℤ) (k₁ k₂ k₃ : ℤ)
    (hdξ : dX (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) = k₁) (hdω : dW (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) = k₂) (hdη : dW (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι η.1) = k₃) :
    (associatedCycle ((PointClosure.reducedStructure y).ideal.comap f) dX k₁ : AlgebraicCycle X ℤ) (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1) *
      (associatedCycle ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) dW k₂ : AlgebraicCycle W ℤ) (((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g).subschemeι ω.1) =
    (associatedCycle ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)) dW k₃ : AlgebraicCycle W ℤ) (((PointClosure.reducedStructure y).ideal.comap (g ≫ f)).subschemeι η.1) := by
  rw [associatedCycle_apply_genericPoint_of_dimension ((PointClosure.reducedStructure y).ideal.comap f) dX k₁ ξ hdξ,
    associatedCycle_apply_genericPoint_of_dimension ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) dW k₂ ω hdω,
    associatedCycle_apply_genericPoint_of_dimension ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)) dW k₃ η hdη]
  change (componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap f) ξ : ℤ) * (componentMultiplicity ((PointClosure.reducedStructure (((PointClosure.reducedStructure y).ideal.comap f).subschemeι ξ.1)).ideal.comap g) ω : ℤ) =
    (componentMultiplicity ((PointClosure.reducedStructure y).ideal.comap (g ≫ f)) η : ℤ)
  rw [← Nat.cast_mul, comap_pointClosure_tower_componentMultiplicity_mul f g y ξ ω hξ hω η hη]

end PointClosureTower

/-- Flatness and the codimension-one hypotheses make the closed-fiber quotient
length finite; this justifies its natural-valued use as a multiplicity. -/
theorem comap_pointClosure_quotient_length_lt_top [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y) (hy : Order.coheight y = 1)
    (x : X) (hx : Order.coheight x ≤ 1) (hxy : f x = y) :
    Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x) < ⊤ := by
  obtain ⟨ξ, rfl⟩ := PointClosure.exists_comap_genericPoint_of_eq f y hy x hx hxy
  rw [← comapPointClosureStalk_length_eq_quotient f y ξ.1 hxy]
  exact componentMultiplicity_length_lt_top _ ξ

/-- At a point lying over the original codimension-one point, the associated-cycle
coefficient is the finite closed-fiber quotient length. -/
theorem associatedCycle_comap_pointClosure_apply_of_eq [IsLocallyNoetherian X]
    {Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y) (hy : Order.coheight y = 1)
    (d : X → ℤ) (k : ℤ) (x : X) (hx : Order.coheight x ≤ 1) (hxy : f x = y)
    (hd : d x = k) :
    (associatedCycle ((PointClosure.reducedStructure y).ideal.comap f) d k :
      AlgebraicCycle X ℤ) x =
      ((Module.length (X.presheaf.stalk x) (f.sourceStalkQuotient x)).toNat : ℤ) := by
  obtain ⟨ξ, rfl⟩ := PointClosure.exists_comap_genericPoint_of_eq f y hy x hx hxy
  exact associatedCycle_comap_pointClosure_apply_of_coheight f y hy d k ξ.1 hx hd

/-- The associated cycle of a reduced point closure has coefficient one at
that point (in the prescribed dimension) and zero elsewhere. -/
theorem associatedCycle_pointClosure_apply [IsLocallyNoetherian X]
    (x : X) (d : X → ℤ) (k : ℤ) (y : X) :
    ((Scheme.PointClosure.reducedStructure x).ideal.associatedCycle d k).1 y =
      @ite ℤ (y = x ∧ d x = k) (Classical.propDecidable _) 1 0 := by
  classical
  let Z := (Scheme.PointClosure.reducedStructure x).ideal
  haveI : IsReduced Z.subscheme :=
    inferInstanceAs (IsReduced (vanishingIdeal (Scheme.PointClosure.closedSubset x)).subscheme)
  have hrange : Set.range Z.subschemeι = closure {x} :=
    Scheme.PointClosure.range_ι x
  obtain ⟨z, hz⟩ : ∃ z, Z.subschemeι z = x := by
    rw [← Set.mem_range, hrange]
    exact subset_closure (Set.mem_singleton x)
  have hc : closure {z} = (Set.univ : Set Z.subscheme) := by
    rw [Z.subschemeι.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hz]
    ext w
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    rw [← hrange]
    exact ⟨w, rfl⟩
  haveI : IrreducibleSpace Z.subscheme :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set Z.subscheme)
      rw [← hc]
      exact isIrreducible_singleton.closure)
  have hgeneric : genericPoints Z.subscheme = {z} := by
    rw [genericPoints_eq_singleton]
    congr 1
    exact (genericPoint_spec Z.subscheme).eq hc
  let ξ : genericPoints Z.subscheme := ⟨z, by rw [hgeneric]; exact Set.mem_singleton z⟩
  have hall : ∀ η : genericPoints Z.subscheme, η = ξ := by
    intro η
    apply Subtype.ext
    have h := η.2
    simpa only [hgeneric, Set.mem_singleton_iff] using h
  rw [associatedCycle_apply]
  rw [finsum_eq_single _ ξ (fun η hη ↦ (hη (hall η)).elim)]
  rw [componentCycle_apply, componentMultiplicity_eq_one_of_isReduced]
  simp only [show (Scheme.PointClosure.reducedStructure x).ideal.subschemeι ξ.1 = x from hz]
  split_ifs <;> simp_all

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

/-- The degree-`k` cycle of a closed subscheme, measured using the relative dimension function
of a locally finite type morphism. -/
noncomputable def closedSubschemeCycle
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (Z : X.IdealSheafData) (k : ℤ)
    (hZ : f.closedSubschemeDeltaDimension δ Z ≤ (k : EInt)) :
    AlgebraicGeometry.CycleGroup X (f.relativeDimensionFunction δ) k :=
  @IdealSheafData.associatedCycle X (LocallyOfFiniteType.isLocallyNoetherian f) Z
    (f.relativeDimensionFunction δ) k

/-- Coefficients of the closed-subscheme cycle are the multiplicity-weighted sum over its
dimension-`k` generic points. -/
theorem closedSubschemeCycle_apply
    {X S : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (Z : X.IdealSheafData) (k : ℤ)
    (hZ : f.closedSubschemeDeltaDimension δ Z ≤ (k : EInt)) (x : X) :
    (closedSubschemeCycle f δ Z k hZ : AlgebraicCycle X ℤ) x =
      ∑ᶠ ξ : genericPoints Z.subscheme,
        @ite ℤ (f.relativeDimensionFunction δ (Z.subschemeι ξ.1) = k)
          (Classical.propDecidable _)
          (@IdealSheafData.componentCycle X
            (LocallyOfFiniteType.isLocallyNoetherian f) Z ξ x) 0 := rfl

end AlgebraicGeometry.Scheme.Hom
