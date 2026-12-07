module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HodgeChern.Local
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FormComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Underlying
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Coefficients for the projective-space Hodge Čech comparison

The local logarithmic family takes values in the additive presented de Rham terms.
Here it is transported by the specified presented-to-exterior map to the additive sheaves
underlying the Hodge coefficient modules. The resulting Čech class is sent to ordinary module sheaf cohomology by the canonical
resolution comparison β α⁻¹, with scalars restricted along the structure morphism to `Spec A`.

This file imports `HodgeChern.Local`, so the final `HodgeChern` interface can import it
without a dependency cycle.
The local family is unsigned. The total cup-product sign `(-1)^(p*(p-1)/2)` belongs to the
cycle-to-cohomology comparison below (Stacks, Section 50.9).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

/-- The specified coefficient identification for the local logarithmic Hodge family.
Its forward map is the sheafified presented-to-exterior map; its inverse is alternating
wedge multiplication of the degree-one images. -/
def hodgeChernCoefficientIso (A : Type u) [CommRing A] (n p : ℕ) :
    Scheme.DeRham.additiveTerm (toSpec A n) p ≅ hodgeChernAdditiveForm A n p :=
  Scheme.RelativeDifferentials.termExteriorAdditiveIso (toSpec A n) p

/-- The Hodge coefficient identification commutes with restriction of local sections. -/
theorem hodgeChernCoefficientIso_naturality (A : Type u) [CommRing A] (n p : ℕ)
    {U V : (scheme A n).Opensᵒᵖ} (r : U ⟶ V) :
    (Scheme.DeRham.additiveTerm (toSpec A n) p).1.map r ≫
        (hodgeChernCoefficientIso A n p).hom.hom.app V =
      (hodgeChernCoefficientIso A n p).hom.hom.app U ≫
        (hodgeChernAdditiveForm A n p).1.map r :=
  (hodgeChernCoefficientIso A n p).hom.hom.naturality r

/-- The local logarithmic family, now with exterior-power Hodge coefficients.
In degree zero it remains a section on the whole space; restriction to Čech intersections
is performed by the coefficient sheaf restriction maps. -/
def hodgeChernPowerExterior (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → Fin (n + 1)) :
    (hodgeChernForm A n p).val.obj (op (hodgeChernSupport A n p I)) :=
  (hodgeChernCoefficientIso A n p).hom.hom.app (op (hodgeChernSupport A n p I))
    (hodgeChernPower A n p I)

/-- The local exterior-power representative is the image under the specified map. -/
theorem hodgeChernPowerExterior_def (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → Fin (n + 1)) :
    hodgeChernPowerExterior A n p I =
      (Scheme.DeRham.Gysin.formToExterior (toSpec A n) p).val.app
        (op (hodgeChernSupport A n p I)) (hodgeChernPower A n p I) := rfl

/-- Restricting a local representative agrees with first restricting the presented form
and then applying the coefficient comparison. -/
theorem hodgeChernPowerExterior_restrict (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → Fin (n + 1)) (V : (scheme A n).Opens)
    (h : V ≤ hodgeChernSupport A n p I) :
    (hodgeChernForm A n p).val.map (homOfLE h).op (hodgeChernPowerExterior A n p I) =
      (hodgeChernCoefficientIso A n p).hom.hom.app (op V)
        ((Scheme.DeRham.additiveTerm (toSpec A n) p).1.map (homOfLE h).op
          (hodgeChernPower A n p I)) := by
  exact (CategoryTheory.congr_fun
    (hodgeChernCoefficientIso_naturality A n p (homOfLE h).op)
    (hodgeChernPower A n p I)).symm

/-- The coordinate cover with indices in the ambient universe of module Čech cohomology.
The lift changes only the universe of the finite index type. -/
abbrev hodgeChernComparisonCover (A : Type u) [CommRing A] (n : ℕ) :
    ULift.{u} (Fin (n + 1)) → (scheme A n).Opens :=
  fun i ↦ hodgeChernCover A n i.down

/-- Lifting the finite coordinate index preserves the covering property. -/
theorem hodgeChernComparisonCover_iSup (A : Type u) [CommRing A] (n : ℕ) :
    iSup (hodgeChernComparisonCover A n) = ⊤ := by
  simpa [hodgeChernComparisonCover] using hodgeChernCover_iSup A n

/-- The canonical slice family for the coordinate cover. -/
abbrev hodgeChernComparisonFamily (A : Type u) [CommRing A] (n : ℕ) :=
  TopologicalSpace.Opens.Cover.overFamily ⊤ (hodgeChernComparisonCover A n)
    (hodgeChernComparisonCover_iSup A n)

/-- Module Čech cohomology with its `A`-action induced by `ℙⁿ_A → Spec A`. -/
abbrev hodgeChernModuleCech (A : Type u) [CommRing A] (n p : ℕ) : ModuleCat A :=
  (ModuleCat.restrictScalars (Scheme.Hom.globalSectionsMap (toSpec A n))).obj
    (RingedSpace.ModuleCech.cohomology ⊤ (hodgeChernComparisonFamily A n)
      (hodgeChernForm A n p) p)

/-- The `A`-linear comparison from module Čech to ordinary Hodge cohomology. Its underlying
roof is the specified β followed by the unique inverse of α, never an existential choice
of a normalized comparison. -/
def hodgeChernModuleComparison (A : Type u) [CommRing A] (n p : ℕ) :
    hodgeChernModuleCech A n p ⟶ hodgeCohomology A n p :=
  (ModuleCat.restrictScalars (Scheme.Hom.globalSectionsMap (toSpec A n))).map
    (RingedSpace.ModuleCech.Comparison.canonicalToOrdinary ⊤
      (hodgeChernComparisonFamily A n)
      (TopologicalSpace.Opens.Cover.coversTop_overFamily ⊤ _
        (hodgeChernComparisonCover_iSup A n)) (hodgeChernForm A n p) p)

/-- The canonical identification of additive and underlying module Čech cohomology. -/
def hodgeChernCechModuleIso (A : Type u) [CommRing A] (n p : ℕ) :
    RingedSpace.moduleCechCohomology (hodgeChernComparisonCover A n)
        (hodgeChernForm A n p) p ≅
      (forget₂ (ModuleCat A) AddCommGrpCat).obj (hodgeChernModuleCech A n p) :=
  (RingedSpace.ModuleCech.Underlying.homologyAppIso ⊤ (hodgeChernComparisonCover A n)
    (hodgeChernComparisonCover_iSup A n) (hodgeChernForm A n p) p).symm

/-- The additive Čech comparison obtained from the same module comparison. -/
def hodgeChernCechComparison (A : Type u) [CommRing A] (n p : ℕ) :
    RingedSpace.moduleCechCohomology (hodgeChernComparisonCover A n)
        (hodgeChernForm A n p) p ⟶
      (forget₂ (ModuleCat A) AddCommGrpCat).obj (hodgeCohomology A n p) :=
  (hodgeChernCechModuleIso A n p).hom ≫
    (forget₂ (ModuleCat A) AddCommGrpCat).map (hodgeChernModuleComparison A n p)

/-- The comparison preserves the affine-base scalar action. -/
theorem hodgeChernModuleComparison_smul (A : Type u) [CommRing A] (n p : ℕ)
    (a : A) (x : hodgeChernModuleCech A n p) :
    hodgeChernModuleComparison A n p (a • x) =
      a • hodgeChernModuleComparison A n p x :=
  (hodgeChernModuleComparison A n p).hom.map_smul a x

/-- Every Čech intersection is contained in the support of its local logarithmic form.
In degree zero this is the inclusion into the whole space, not an equality of supports. -/
theorem hodgeChernIntersection_le_support (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → ULift.{u} (Fin (n + 1))) :
    TopCat.Presheaf.Cech.intersection (hodgeChernComparisonCover A n) I ≤
      hodgeChernSupport A n p (fun k ↦ (I k).down) := by
  by_cases hp : p = 0
  · simp [hodgeChernSupport, hp]
  · simp [hodgeChernSupport, hp, TopCat.Presheaf.Cech.intersection,
      hodgeChernComparisonCover, hodgeChernCover]

/-- The unsigned local family restricted to the actual Čech intersections. -/
def hodgeChernCochainCoordinates (A : Type u) [CommRing A] (n p : ℕ) :
    TopCat.Presheaf.Cech.term (hodgeChernComparisonCover A n)
      (hodgeChernAdditiveForm A n p).1 p :=
  fun I ↦ (hodgeChernAdditiveForm A n p).1.map
    (homOfLE (hodgeChernIntersection_le_support A n p I)).op
    (hodgeChernPowerExterior A n p (fun k ↦ (I k).down))

/-- The unsigned logarithmic cochain in the ordinary additive Čech complex. -/
def hodgeChernCochain (A : Type u) [CommRing A] (n p : ℕ) :
    (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
      (hodgeChernForm A n p)).X p :=
  (TopCat.Presheaf.Cech.termIso (hodgeChernComparisonCover A n)
    (hodgeChernAdditiveForm A n p).1 p).inv (hodgeChernCochainCoordinates A n p)

/-- Evaluating the cochain gives exactly the restricted local exterior form. -/
theorem hodgeChernCochain_component (A : Type u) [CommRing A] (n p : ℕ)
    (I : Fin (p + 1) → ULift.{u} (Fin (n + 1))) :
    (TopCat.Presheaf.Cech.termIso (hodgeChernComparisonCover A n)
        (hodgeChernAdditiveForm A n p).1 p).hom (hodgeChernCochain A n p) I =
      (hodgeChernAdditiveForm A n p).1.map
        (homOfLE (hodgeChernIntersection_le_support A n p I)).op
        (hodgeChernPowerExterior A n p (fun k ↦ (I k).down)) := by
  change ((TopCat.Presheaf.Cech.termIso _ _ p).hom
    ((TopCat.Presheaf.Cech.termIso _ _ p).inv (hodgeChernCochainCoordinates A n p))) I = _
  simp
  rfl

/-- Degree zero restricts the global unit representative to each chart intersection. -/
theorem hodgeChernCochain_zero_component (A : Type u) [CommRing A] (n : ℕ)
    (I : Fin 1 → ULift.{u} (Fin (n + 1))) :
    hodgeChernCochainCoordinates A n 0 I =
      (hodgeChernAdditiveForm A n 0).1.map
        (homOfLE (hodgeChernIntersection_le_support A n 0 I)).op
        ((hodgeChernCoefficientIso A n 0).hom.hom.app (op ⊤)
          (Scheme.DeRham.logarithmicGenerator (toSpec A n) 0 ⊤ Fin.elim0)) := by
  rfl

/-- The Alexander--Whitney cup on diagonal Hodge Čech coordinates. The two tuples
share their endpoint. After restriction to the full intersection, the specified coefficient
identification transports the wedge product; `(-1)^(p*q)` is the total Hodge cup sign. -/
def hodgeChernCochainCup (A : Type u) [CommRing A] (n p q : ℕ)
    (x : TopCat.Presheaf.Cech.term (hodgeChernComparisonCover A n)
      (hodgeChernAdditiveForm A n p).1 p)
    (y : TopCat.Presheaf.Cech.term (hodgeChernComparisonCover A n)
      (hodgeChernAdditiveForm A n q).1 q) :
    TopCat.Presheaf.Cech.term (hodgeChernComparisonCover A n)
      (hodgeChernAdditiveForm A n (p + q)).1 (p + q) := fun I ↦ by
  let L : Fin (p + 1) → ULift.{u} (Fin (n + 1)) :=
    fun k ↦ I ⟨k.val, by omega⟩
  let R : Fin (q + 1) → ULift.{u} (Fin (n + 1)) :=
    fun k ↦ I ⟨p + k.val, by omega⟩
  let U := TopCat.Presheaf.Cech.intersection (hodgeChernComparisonCover A n) I
  have hL : U ≤ TopCat.Presheaf.Cech.intersection (hodgeChernComparisonCover A n) L :=
    le_iInf fun k : Fin (p + 1) ↦
      iInf_le (fun t : Fin (p + q + 1) ↦ hodgeChernComparisonCover A n (I t))
        ⟨k.val, by omega⟩
  have hR : U ≤ TopCat.Presheaf.Cech.intersection (hodgeChernComparisonCover A n) R :=
    le_iInf fun k : Fin (q + 1) ↦
      iInf_le (fun t : Fin (p + q + 1) ↦ hodgeChernComparisonCover A n (I t))
        ⟨p + k.val, by omega⟩
  let xU := (hodgeChernCoefficientIso A n p).inv.hom.app (op U)
    ((hodgeChernAdditiveForm A n p).1.map (homOfLE hL).op (x L))
  let yU := (hodgeChernCoefficientIso A n q).inv.hom.app (op U)
    ((hodgeChernAdditiveForm A n q).1.map (homOfLE hR).op (y R))
  exact ((-1 : ℤ) ^ (p * q)) •
    (hodgeChernCoefficientIso A n (p + q)).hom.hom.app (op U)
      ((SheafOfModules.RingedSite.DeRham.wedgeComponent
          (RingedSpace.DeRham.structureMap (toSpec A n).toLRSHom.toShHom) p q).val.app
        (op U)
        (SheafOfModules.RingedSite.tensorSection
          (RingedSpace.DeRham.coefficients (toSpec A n).toLRSHom.toShHom)
          (op U) xU yU))

/-- The signed logarithmic representatives multiply by the actual total Čech cup.
In particular, iterating the degree-one representative gives the factor
`(-1)^(p*(p-1)/2)` of Stacks, Section 50.9, including the degree-zero unit. -/
theorem hodgeChernPower_cup_compatibility (A : Type u) [CommRing A] (n p q : ℕ) :
    ((-1 : ℤ) ^ ((p + q) * (p + q - 1) / 2)) •
        hodgeChernCochainCoordinates A n (p + q) =
      hodgeChernCochainCup A n p q
        (((-1 : ℤ) ^ (p * (p - 1) / 2)) • hodgeChernCochainCoordinates A n p)
        (((-1 : ℤ) ^ (q * (q - 1) / 2)) • hodgeChernCochainCoordinates A n q) := by
  sorry

/-- The logarithmic cochain is closed. This is the alternating Čech identity for consecutive
coordinate ratios, including restriction of the global unit in degree zero. -/
theorem hodgeChernCochain_isCocycle (A : Type u) [CommRing A] (n p : ℕ) :
    (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
      (hodgeChernForm A n p)).d p (p + 1) (hodgeChernCochain A n p) = 0 := by
  sorry

/-- The actual cycle obtained via the canonical kernel identification; no preimage is chosen. -/
def hodgeChernCycle (A : Type u) [CommRing A] (n p : ℕ) :
    (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
      (hodgeChernForm A n p)).cycles p :=
  ((RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
    (hodgeChernForm A n p)).sc p).abCyclesIso.inv
      ⟨hodgeChernCochain A n p, by
        change (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
          (hodgeChernForm A n p)).d p ((ComplexShape.up ℕ).next p)
            (hodgeChernCochain A n p) = 0
        rw [show (ComplexShape.up ℕ).next p = p + 1 from
          (ComplexShape.up ℕ).next_eq' (by rfl)]
        exact hodgeChernCochain_isCocycle A n p⟩

/-- The constructed cycle includes to the specified logarithmic cochain. -/
theorem hodgeChernCycle_iCycles (A : Type u) [CommRing A] (n p : ℕ) :
    (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
      (hodgeChernForm A n p)).iCycles p (hodgeChernCycle A n p) =
        hodgeChernCochain A n p := by
  exact ((RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
    (hodgeChernForm A n p)).sc p).abCyclesIso_inv_apply_iCycles _

/-- The unsigned additive Čech class of the logarithmic cycle. -/
def hodgeChernCechClass (A : Type u) [CommRing A] (n p : ℕ) :
    RingedSpace.moduleCechCohomology (hodgeChernComparisonCover A n)
      (hodgeChernForm A n p) p :=
  (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
    (hodgeChernForm A n p)).homologyπ p (hodgeChernCycle A n p)

/-- The signed logarithmic class in ordinary `A`-module Hodge cohomology. The sign is the
one in the cup-product convention of Stacks, Section 50.9. -/
def hodgeChernClass (A : Type u) [CommRing A] (n p : ℕ) : hodgeCohomology A n p :=
  hodgeChernCechComparison A n p
    (((-1 : ℤ) ^ (p * (p - 1) / 2)) • hodgeChernCechClass A n p)

/-- The signed cycle-to-homology formula, with the canonical comparison specified. -/
theorem hodgeChernClass_cycleToHomology (A : Type u) [CommRing A] (n p : ℕ) :
    hodgeChernClass A n p = hodgeChernCechComparison A n p
      (((-1 : ℤ) ^ (p * (p - 1) / 2)) •
        (RingedSpace.moduleCechComplex (hodgeChernComparisonCover A n)
          (hodgeChernForm A n p)).homologyπ p (hodgeChernCycle A n p)) := rfl

end AlgebraicGeometry.ProjectiveSpace
