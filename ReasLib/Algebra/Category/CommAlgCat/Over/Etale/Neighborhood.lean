module

public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import ReasLib.RingTheory.Etale.Neighborhood.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointed etale over-objects as neighborhoods

The category `CommAlgCat.Over.Etale.category R κ(p)` is a convenient
source-facing presentation.  The reusable geometric owner is
`PrimeSpectrum.EtaleNeighborhood p`; this leaf supplies the bridge between
the two presentations without introducing a second category or hiding the
selected point.  Ring-level localization data remains under
`PrimeSpectrum.EtaleNeighborhood`; the bundled `CommAlgCat` localization
object is placed here because it is the only part requiring a category.

@stack 04GV
-/

universe u v

namespace CommAlgCat.Over.Etale

/-- The point selected by an object over `κ(p)` is the kernel of its map to
the residue field. -/
@[stacks 04GV "selected point of a pointed etale algebra"]
noncomputable def selectedPoint
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) : PrimeSpectrum A.obj.left :=
  ⟨RingHom.ker A.obj.hom.hom.toRingHom, RingHom.ker_isPrime _⟩

/-- The selected point of a pointed etale over-object lies over the base
point. -/
@[stacks 04GV "lying-over equation for a pointed etale algebra"]
theorem selectedPoint_over
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    p.asIdeal = Ideal.comap (algebraMap R A.obj.left) (selectedPoint p A).asIdeal := by
  ext r
  change r ∈ p.asIdeal ↔ A.obj.hom.hom (algebraMap R A.obj.left r) = 0
  rw [A.obj.hom.hom.commutes, Ideal.algebraMap_residueField_eq_zero]

/-- The selected point has the same residue field as the base point. -/
@[stacks 04GV "residue-field bijectivity of a pointed etale algebra"]
theorem selectedPoint_residueField_bijective
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    Function.Bijective
      (Ideal.ResidueField.map p.asIdeal (selectedPoint p A).asIdeal
        (algebraMap R A.obj.left) (selectedPoint_over p A)) := by
  let q := (selectedPoint p A).asIdeal
  let f := Ideal.ResidueField.map p.asIdeal q
    (algebraMap R A.obj.left) (selectedPoint_over p A)
  let g : q.ResidueField →+* p.asIdeal.ResidueField :=
    Ideal.ResidueField.lift q A.obj.hom.hom.toRingHom le_rfl (by
      intro a ha
      exact isUnit_iff_ne_zero.mpr ha)
  have hgf : g.comp f = RingHom.id _ := by
    apply Ideal.ResidueField.ringHom_ext
    ext r
    simp [g, f, A.obj.hom.hom.commutes]
  have hfg : f.comp g = RingHom.id _ := by
    apply RingHom.ext
    intro a
    apply RingHom.injective g
    exact congrArg (fun k : p.asIdeal.ResidueField →+* p.asIdeal.ResidueField => k (g a)) hgf
  exact ⟨RingHom.injective f, fun a => ⟨g a, congrArg (fun k : q.ResidueField →+* q.ResidueField => k a) hfg⟩⟩

/-- Pointed algebra arrows are determined by their values on the source ring. -/
theorem pointedHom_ext
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    {A C : category R p.asIdeal.ResidueField} {f g : A ⟶ C}
    (h : ∀ a : A.obj.left, f.hom.left.hom a = g.hom.left.hom a) : f = g := by
  apply CategoryTheory.ObjectProperty.hom_ext
  apply CategoryTheory.Over.OverMorphism.ext
  apply CommAlgCat.hom_ext
  exact AlgHom.ext h

/-- A map to the base residue field is determined by its selected prime and
its scalar compatibility. -/
theorem pointMap_ext
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField)
    (g : A.obj.left →ₐ[R] p.asIdeal.ResidueField)
    (hker : RingHom.ker g.toRingHom = (selectedPoint p A).asIdeal) :
    g = A.obj.hom.hom := by
  let q := (selectedPoint p A).asIdeal
  let f := Ideal.ResidueField.map p.asIdeal q
    (algebraMap R A.obj.left) (selectedPoint_over p A)
  let g₁ : q.ResidueField →+* p.asIdeal.ResidueField :=
    Ideal.ResidueField.lift q A.obj.hom.hom.toRingHom le_rfl (by
      intro a ha
      exact isUnit_iff_ne_zero.mpr ha)
  let g₂ : q.ResidueField →+* p.asIdeal.ResidueField :=
    Ideal.ResidueField.lift q g.toRingHom hker.symm.le (by
      intro a ha
      apply isUnit_iff_ne_zero.mpr
      intro hz
      apply ha
      change a ∈ (selectedPoint p A).asIdeal
      rw [← hker]
      exact hz)
  have h₁ : g₁.comp f = RingHom.id _ := by
    apply Ideal.ResidueField.ringHom_ext
    ext r
    simp [g₁, f, A.obj.hom.hom.commutes]
  have h₂ : g₂.comp f = RingHom.id _ := by
    apply Ideal.ResidueField.ringHom_ext
    ext r
    simp [g₂, f, g.commutes]
  have he : g₁ = g₂ := by
    apply RingHom.ext
    intro z
    obtain ⟨w, rfl⟩ := (selectedPoint_residueField_bijective p A).surjective z
    exact (congrArg (fun h : p.asIdeal.ResidueField →+* p.asIdeal.ResidueField => h w) h₁).trans
      (congrArg (fun h : p.asIdeal.ResidueField →+* p.asIdeal.ResidueField => h w) h₂).symm
  apply AlgHom.ext
  intro a
  have h := congrArg (fun k : q.ResidueField →+* p.asIdeal.ResidueField =>
    k (algebraMap A.obj.left q.ResidueField a)) he
  simpa [g₁, g₂] using h.symm

/-- Convert a pointed etale over-object into the canonical bundled
neighborhood owner. -/
@[stacks 04GV "pointed etale algebra to etale neighborhood"]
noncomputable def toNeighborhood
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    PrimeSpectrum.EtaleNeighborhood.{u, u} p :=
  letI : Algebra.Etale R A.obj.left :=
    (RingHom.etale_algebraMap (R := R) (S := A.obj.left)).mp A.property
  PrimeSpectrum.EtaleNeighborhood.of (selectedPoint p A)
    (selectedPoint_over p A) (selectedPoint_residueField_bijective p A)

/-- The bridge preserves the carrier by construction. -/
@[simp, stacks 04GV "carrier of a pointed etale neighborhood"]
theorem toNeighborhood_carrier
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    (toNeighborhood p A).carrier = A.obj.left := rfl

/-- The bridge preserves the selected point by construction. -/
@[simp, stacks 04GV "point of a pointed etale neighborhood"]
theorem toNeighborhood_selectedPoint
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    (toNeighborhood p A).point = selectedPoint p A := rfl

/-- The carrier and selected point of the bridge are its defining data. -/
@[stacks 04GV "specification of a pointed etale neighborhood"]
theorem toNeighborhood_spec
    {R : Type u} [CommRing R] (p : PrimeSpectrum R)
    (A : category R p.asIdeal.ResidueField) :
    (toNeighborhood p A).carrier = A.obj.left ∧
      (toNeighborhood p A).point = selectedPoint p A := ⟨rfl, rfl⟩

end CommAlgCat.Over.Etale

namespace PrimeSpectrum.EtaleNeighborhood

/-- The localization of an etale neighborhood as a commutative algebra over
`Rₚ`.  This categorical wrapper uses the named, non-global ring-level
`U.localizationAlgebra`, so the scalar choice remains explicit at the
category boundary. -/
@[stacks 04GV "localized etale-neighborhood algebra object"]
noncomputable def localizationObject
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    CommAlgCat (Localization.AtPrime p.asIdeal) := by
  letI : Algebra (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime U.point.asIdeal) := U.localizationAlgebra
  exact CommAlgCat.of (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime U.point.asIdeal)

end PrimeSpectrum.EtaleNeighborhood
