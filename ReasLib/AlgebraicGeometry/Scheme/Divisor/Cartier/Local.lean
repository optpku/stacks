module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier
public import Mathlib.AlgebraicGeometry.AffineScheme
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units.Map

/-!
# Local Cartier classes

On an arbitrary scheme, meromorphic units on an open determine sections of
`𝒦_S^⁎ / 𝒪_S^⁎`. Sections whose germs are nonzerodivisors give such units
through localization and sheafification. This file records their local Cartier
classes, restriction and multiplication computations, and invariance under
changing a principal generator by a structure-sheaf unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology S.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The local Cartier class of a meromorphic unit on an open `U`. -/
def ofMeromorphicUnitsOn (U : S.Opens)
    (f : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ) :
    (cartierDivisorAddSheaf S).1.obj (op U) :=
  ((cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
      (op U)).hom
    (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf f)

/-- `ofMeromorphicUnitsOn` is the `U`-component of the cokernel projection on a meromorphic
unit. -/
theorem ofMeromorphicUnitsOn_eq (U : S.Opens)
    (f : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ) :
    ofMeromorphicUnitsOn U f =
      ((cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
          (op U)).hom
        (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf f) :=
  rfl

/-- Global `ofMeromorphicUnits` is the `U = ⊤` case of `ofMeromorphicUnitsOn`. -/
theorem ofMeromorphicUnits_eq_ofMeromorphicUnitsOn_top
    (f : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op ⊤))ˣ) :
    ofMeromorphicUnits S f = ofMeromorphicUnitsOn (⊤ : S.Opens) f :=
  rfl

/-- A nonzerodivisor on an affine open is a meromorphic-function denominator. -/
theorem mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors
    (U : S.affineOpens) (f : Γ(S, U)) (hf : f ∈ nonZeroDivisors (Γ(S, U))) :
    f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op (U : S.Opens)) := by
  change f ∈ ⨅ x : (U : S.Opens),
    (nonZeroDivisors (S.presheaf.stalk x.1)).comap
      (S.presheaf.germ (U : S.Opens) x.1 x.2).hom
  simp only [Submonoid.mem_iInf, Submonoid.mem_comap]
  intro x
  letI := U.2.isLocalization_stalk x
  exact IsLocalization.nonZeroDivisors_le_comap
    (U.2.primeIdealOf x).asIdeal.primeCompl (S.presheaf.stalk x.1) hf

/-- The meromorphic unit on `U` represented by a meromorphic-function denominator. -/
def meromorphicUnitOfDenominator {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ :=
  let G := S.toLocallyRingedSpace.meromorphicFunctionDenominators
  Units.map
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology S.toTopCat)
          G.localizationPresheaf).app (op U)).hom.toMonoidHom
    (IsLocalization.map_units (G.localizationPresheaf.obj (op U)) ⟨f, hf⟩).unit

set_option backward.isDefEq.respectTransparency false in
/-- The underlying meromorphic section of a denominator unit is its canonical image. -/
theorem meromorphicUnitOfDenominator_val {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    (meromorphicUnitOfDenominator f hf).val =
      ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)) f := by
  simp only [meromorphicUnitOfDenominator, Units.coe_map, IsUnit.unit_spec]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (toSheafify_naturality (Opens.grothendieckTopology S.toTopCat)
        S.presheaf.toTotalQuotientPresheaf) (op U)) f

/-- The local Cartier class of a meromorphic-function denominator, viewed as a meromorphic
unit. -/
def ofNonZeroDivisor {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    (cartierDivisorAddSheaf S).1.obj (op U) :=
  ofMeromorphicUnitsOn U (meromorphicUnitOfDenominator f hf)

/-- `ofNonZeroDivisor` is the local Cartier class of the associated meromorphic unit. -/
theorem ofNonZeroDivisor_eq {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    ofNonZeroDivisor f hf = ofMeromorphicUnitsOn U (meromorphicUnitOfDenominator f hf) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local Cartier class of a denominator commutes with open restriction. -/
theorem ofNonZeroDivisor_restrict {U V : S.Opens} (i : V ⟶ U) (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    (cartierDivisorAddSheaf S).1.map i.op (ofNonZeroDivisor f hf) =
      ofNonZeroDivisor (S.presheaf.map i.op f)
        (S.toLocallyRingedSpace.meromorphicFunctionDenominators.map i.op hf) := by
  have h_injective (A : Sheaf (Opens.grothendieckTopology S.toTopCat) CommRingCat.{u})
      {W : (TopologicalSpace.Opens S.toTopCat)ᵒᵖ} : Function.Injective (Sheaf.unitsAddSheafValue A (U := W)) := by
    intro x y h
    dsimp only [Sheaf.unitsAddSheafValue, Sheaf.unitsAddSheaf, Sheaf.unitsSheaf] at h ⊢
    exact Units.ext h
  have h_map (A : Sheaf (Opens.grothendieckTopology S.toTopCat) CommRingCat.{u})
      {W Z : (TopologicalSpace.Opens S.toTopCat)ᵒᵖ} (j : W ⟶ Z) (x : (Sheaf.unitsAddSheaf A).1.obj W) :
      Sheaf.unitsAddSheafValue A ((Sheaf.unitsAddSheaf A).1.map j x) =
        A.1.map j (Sheaf.unitsAddSheafValue A x) := rfl
  unfold ofNonZeroDivisor ofMeromorphicUnitsOn
  refine ((cokernel.π (Sheaf.unitsAddMap
    S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.naturality_apply
      i.op (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf
        (meromorphicUnitOfDenominator f hf))).symm.trans ?_
  apply congrArg ((cokernel.π (Sheaf.unitsAddMap
    S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app (op V))
  apply h_injective
  rw [h_map, Sheaf.unitsAddSheafValue_section, Sheaf.unitsAddSheafValue_section]
  simp only [meromorphicUnitOfDenominator_val]
  exact (S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.naturality_apply i.op f).symm

set_option backward.isDefEq.respectTransparency false in
/-- The local Cartier projection sends multiplication of meromorphic units to addition. -/
theorem ofMeromorphicUnitsOn_mul {U : S.Opens}
    (f g : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ) :
    ofMeromorphicUnitsOn U (f * g) = ofMeromorphicUnitsOn U f + ofMeromorphicUnitsOn U g := by
  have h_injective (A : Sheaf (Opens.grothendieckTopology S.toTopCat) CommRingCat.{u})
      {W : (TopologicalSpace.Opens S.toTopCat)ᵒᵖ} : Function.Injective (Sheaf.unitsAddSheafValue A (U := W)) := by
    intro x y h
    dsimp only [Sheaf.unitsAddSheafValue, Sheaf.unitsAddSheaf, Sheaf.unitsSheaf] at h ⊢
    exact Units.ext h
  have h_add (A : Sheaf (Opens.grothendieckTopology S.toTopCat) CommRingCat.{u})
      {W : (TopologicalSpace.Opens S.toTopCat)ᵒᵖ} (x y : (Sheaf.unitsAddSheaf A).1.obj W) :
      Sheaf.unitsAddSheafValue A (x + y) =
        Sheaf.unitsAddSheafValue A x * Sheaf.unitsAddSheafValue A y := rfl
  let q := ((cokernel.π
    (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app (op U)).hom
  change q (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf (f * g)) =
    q (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf f) +
      q (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf g)
  refine (congrArg q ?_).trans (q.map_add _ _)
  apply h_injective
  rw [Sheaf.unitsAddSheafValue_section, h_add,
    Sheaf.unitsAddSheafValue_section, Sheaf.unitsAddSheafValue_section]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A unit of the structure sheaf has zero local Cartier class. -/
theorem ofMeromorphicUnitsOn_structureUnit {U : S.Opens} (g : Γ(S, U)ˣ) :
    ofMeromorphicUnitsOn U
      (Units.map ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)).hom.toMonoidHom g) = 0 := by
  have h := congrArg (fun k => ((k.hom.app (op U)).hom (Sheaf.unitsAddSheafSection S.sheaf g)))
    (unitsAddMap_toMeromorphic_comp_π S)
  change ((cokernel.π
      (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
        (op U)).hom
      (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf
        (Units.map ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)).hom.toMonoidHom
          (Sheaf.unitsAddSheafUnit S.sheaf (Sheaf.unitsAddSheafSection S.sheaf g)))) = 0 at h
  rw [Sheaf.unitsAddSheafUnit_section S.sheaf g] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A section whose germs are nonzerodivisors is a nonzerodivisor on sections. -/
theorem mem_nonZeroDivisors_of_denominator {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U)) :
    f ∈ nonZeroDivisors Γ(S, U) := by
  rw [← nonZeroDivisorsRight_eq_nonZeroDivisors]
  intro a ha
  apply TopCat.Presheaf.section_ext S.sheaf U
  intro x hx
  rw [map_zero]
  apply (Submonoid.mem_iInf.mp hf ⟨x, hx⟩).2
  change (S.presheaf.germ U x hx).hom a * (S.presheaf.germ U x hx).hom f = 0
  rw [← map_mul, ha, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A denominator that is already a structure-sheaf unit has zero local Cartier class. -/
theorem ofNonZeroDivisor_eq_zero_of_isUnit {U : S.Opens} (f : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U))
    (hunit : IsUnit f) : ofNonZeroDivisor f hf = 0 := by
  have h : meromorphicUnitOfDenominator f hf =
      Units.map ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)).hom.toMonoidHom hunit.unit := by
    apply Units.ext
    simp only [Units.coe_map, meromorphicUnitOfDenominator_val, hunit.unit_spec]
    rfl
  change ofMeromorphicUnitsOn U (meromorphicUnitOfDenominator f hf) = 0
  rw [h, ofMeromorphicUnitsOn_structureUnit]

set_option backward.isDefEq.respectTransparency false in
/-- Two meromorphic-function denominators generating the same principal ideal determine the
same local Cartier class. -/
theorem ofNonZeroDivisor_eq_of_span_eq {U : S.Opens} (f g : Γ(S, U))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U))
    (hg : g ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op U))
    (hspan : Ideal.span ({f} : Set (Γ(S, U))) = Ideal.span ({g} : Set (Γ(S, U)))) :
    ofNonZeroDivisor f hf = ofNonZeroDivisor g hg := by
  obtain ⟨a, ha⟩ := Ideal.span_singleton_le_span_singleton.mp hspan.ge
  obtain ⟨b, hb⟩ := Ideal.span_singleton_le_span_singleton.mp hspan.le
  have hfreg := (isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_denominator f hf)).1
  have hab : a * b = 1 := hfreg (by
    change f * (a * b) = f * 1
    rw [← mul_assoc, ← ha, ← hb, mul_one])
  let v : Γ(S, U)ˣ := ⟨a, b, hab, by simpa only [mul_comm] using hab⟩
  have hv : meromorphicUnitOfDenominator g hg = meromorphicUnitOfDenominator f hf *
      Units.map ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)).hom.toMonoidHom v := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map, meromorphicUnitOfDenominator_val]
    change ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)) g =
      ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)) f *
        ((S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom.app (op U)) a
    rw [ha, map_mul]
  symm
  change ofMeromorphicUnitsOn U (meromorphicUnitOfDenominator g hg) = _
  rw [hv, ofMeromorphicUnitsOn_mul, ofMeromorphicUnitsOn_structureUnit, add_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Two local Cartier sections agree if their restrictions to every affine subopen agree. -/
theorem cartierSection_ext {U : S.Opens}
    (s t : (cartierDivisorAddSheaf S).1.obj (op U))
    (h : ∀ (V : S.affineOpens) (hVU : (V : S.Opens) ≤ U),
      (cartierDivisorAddSheaf S).1.map (homOfLE hVU).op s =
        (cartierDivisorAddSheaf S).1.map (homOfLE hVU).op t) : s = t := by
  apply TopCat.Presheaf.section_ext (cartierDivisorAddSheaf S) U
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens hx
  simpa only [TopCat.Presheaf.germ_res_apply] using
    congrArg (TopCat.Presheaf.germ (cartierDivisorAddSheaf S).1 V x hxV) (h ⟨V, hV⟩ hVU)

end AlgebraicGeometry.Scheme
