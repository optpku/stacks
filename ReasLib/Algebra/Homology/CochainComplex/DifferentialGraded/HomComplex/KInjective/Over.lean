module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.DerivedHom.Over

/-!
# K-injective computation of explicit-base-ring derived Hom

This leaf turns the generic `R`-linear derived-Hom comparison into a resolution-level
equivalence.  The K-injective resolution object itself is owned by the cochain-complex
resolution modules; this file only owns the Hom computation.
-/

@[expose] public section

noncomputable section

universe r u v w

open CategoryTheory
open CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- The shifted derived morphism represented by Hom cohomology into a chosen K-injective target
resolution. -/
@[stacks 0CS6 "K-injective explicit-base-ring Hom cohomology comparison"]
def injectiveDerivedHomOfHomology [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I)
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ)
    (x : (homComplex (R := R) K I).homology n) :
    DerivedCategory.Q.obj K ⟶ (DerivedCategory.Q.obj M)⟦n⟧ :=
  derivedHomOfHomology (R := R) K I n x ≫
    (shiftFunctor _ n).map (asIso (DerivedCategory.Q.map i)).inv

/-- The K-injective Hom-cohomology comparison, bundled as an `R`-linear map. -/
@[stacks 0CS6 "K-injective explicit-base-ring Hom cohomology linear map"]
noncomputable def injectiveDerivedHomLinearMap [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I)
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ) :
    (homComplex (R := R) K I).homology n →ₗ[R]
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) n where
  toFun := injectiveDerivedHomOfHomology (R := R) K i n
  map_add' x y := by
    change derivedHomLinearMap (R := R) K I n (x + y) ≫ _ = _
    rw [map_add, Preadditive.add_comp]
    rfl
  map_smul' a x := by
    change derivedHomLinearMap (R := R) K I n (a • x) ≫ _ = _
    rw [map_smul, Linear.smul_comp]
    rfl

/-- The bundled K-injective comparison evaluates to the canonical pointwise map. -/
@[simp]
theorem injectiveDerivedHomLinearMap_apply [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I)
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ)
    (x : (homComplex (R := R) K I).homology n) :
    injectiveDerivedHomLinearMap (R := R) K i n x =
      injectiveDerivedHomOfHomology (R := R) K i n x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Hom cohomology into a K-injective resolution is bijective onto shifted derived Hom. -/
@[stacks 0CS6 "K-injective explicit-base-ring Hom comparison bijectivity"]
theorem injectiveDerivedHomOfHomology_bijective [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I) [I.IsKInjective]
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ) :
    Function.Bijective (injectiveDerivedHomOfHomology (R := R) K i n) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C := DerivedCategory.Qh
  let s : q.obj (I⟦n⟧) ≅ (q.obj I)⟦n⟧ := (q.commShiftIso n).app I
  have hF : Function.Bijective (F.map : (q.obj K ⟶ (q.obj I)⟦n⟧) → _) := by
    constructor
    · intro f g hfg
      have h : f ≫ s.inv = g ≫ s.inv :=
        (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) (I⟦n⟧)).injective
          (by
            change F.map (f ≫ s.inv) = F.map (g ≫ s.inv)
            simpa only [Functor.map_comp] using congrArg (fun z ↦ z ≫ F.map s.inv) hfg)
      exact (cancel_mono s.inv).mp h
    · intro f
      obtain ⟨g, hg⟩ :=
        (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) (I⟦n⟧)).surjective
          (f ≫ F.map s.inv)
      refine ⟨g ≫ s.hom, ?_⟩
      rw [Functor.map_comp, hg, Category.assoc, ← F.map_comp, s.inv_hom_id]
      simp only [F.map_id, Category.comp_id]
  let e := Iso.homCongr ((DerivedCategory.quotientCompQhIso C).app K)
    ((F.commShiftIso n).app (q.obj I) ≪≫
      (shiftFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso C).app I))
  let t := Iso.homCongr (Iso.refl (DerivedCategory.Q.obj K))
    ((shiftFunctor _ n).mapIso (asIso (DerivedCategory.Q.map i)).symm)
  have h := t.bijective.comp (e.bijective.comp
    (hF.comp (homotopyHomLinearEquiv (R := R) K I n).bijective))
  convert h using 1
  ext x
  simp [injectiveDerivedHomOfHomology, derivedHomOfHomology,
    Functor.shiftedHomMap, ShiftedHom.map, homotopyHomOfHomology,
    e, t, F, q, Iso.homCongr, Category.assoc]

/-- The bundled `R`-linear comparison has the same bijectivity statement as its underlying
function. -/
@[stacks 0CS6 "K-injective explicit-base-ring Hom linear-map bijectivity"]
theorem injectiveDerivedHomLinearMap_bijective [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I) [I.IsKInjective]
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ) :
    Function.Bijective (injectiveDerivedHomLinearMap (R := R) K i n) :=
  injectiveDerivedHomOfHomology_bijective (R := R) K i n

/-- The K-injective Hom-cohomology comparison as a linear equivalence. -/
@[stacks 0CS6 "K-injective explicit-base-ring Hom cohomology linear equivalence"]
noncomputable def injectiveDerivedHomLinearEquiv [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I) [I.IsKInjective]
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ) :
    (homComplex (R := R) K I).homology n ≃ₗ[R]
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) n :=
  LinearEquiv.ofBijective (injectiveDerivedHomLinearMap (R := R) K i n)
    (injectiveDerivedHomLinearMap_bijective (R := R) K i n)

/-- A resolution carries the quasi-isomorphism fact as data; this companion keeps that
source-facing fact at the API boundary instead of asking callers to install the derived
isomorphism instance themselves. -/
@[stacks 070Y "K-injective Hom comparison from a quasi-isomorphism"]
noncomputable def injectiveDerivedHomLinearEquiv_of_quasiIso [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I) [I.IsKInjective]
    [QuasiIso i] (n : ℤ) :
    (homComplex (R := R) K I).homology n ≃ₗ[R]
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) n :=
  injectiveDerivedHomLinearEquiv (R := R) K i n

/-- The K-injective comparison for the identity resolution map. -/
@[stacks 070Y "self K-injective Hom comparison"]
noncomputable def injectiveDerivedHomLinearEquiv_self [HasDerivedCategory.{w} C]
    (K I : CochainComplex C ℤ) [I.IsKInjective] (n : ℤ) :
    (homComplex (R := R) K I).homology n ≃ₗ[R]
      ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) n :=
  injectiveDerivedHomLinearEquiv (R := R) K (𝟙 I) n

/-- The forward map of the K-injective linear equivalence is the canonical comparison. -/
@[simp]
theorem injectiveDerivedHomLinearEquiv_apply [HasDerivedCategory.{w} C]
    (K : CochainComplex C ℤ) {M I : CochainComplex C ℤ} (i : M ⟶ I) [I.IsKInjective]
    [IsIso (DerivedCategory.Q.map i)] (n : ℤ)
    (x : (homComplex (R := R) K I).homology n) :
    injectiveDerivedHomLinearEquiv (R := R) K i n x =
      injectiveDerivedHomLinearMap (R := R) K i n x := rfl

end CategoryTheory.CochainComplex.Enriched.Over.RHom

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- The specified precomposition map inverts a source quasi-isomorphism into a K-injective
target. This certificate concerns the existing Hom-complex map, not an unspecified isomorphism. -/
theorem precomp_quasiIso {K₁ K₂ : CochainComplex C ℤ} (f : K₂ ⟶ K₁)
    [QuasiIso f] (I : CochainComplex C ℤ) [I.IsKInjective] :
    QuasiIso (homComplexMap (R := R) f (𝟙 I)) := by
  letI := HasDerivedCategory.standard C
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  let e₁ := injectiveDerivedHomLinearEquiv_self (R := R) K₁ I n
  let e₂ := injectiveDerivedHomLinearEquiv_self (R := R) K₂ I n
  let t := Iso.homCongr (asIso (DerivedCategory.Q.map f)).symm
    (Iso.refl ((DerivedCategory.Q.obj I)⟦n⟧))
  have h : Function.Bijective (fun x ↦ e₂
      (HomologicalComplex.homologyMap (homComplexMap (R := R) f (𝟙 I)) n x)) := by
    convert t.bijective.comp e₁.bijective using 1
    ext x
    simp only [e₁, e₂, injectiveDerivedHomLinearEquiv_self,
      injectiveDerivedHomLinearEquiv_apply, injectiveDerivedHomLinearMap_apply,
      injectiveDerivedHomOfHomology, Functor.map_id, asIso_inv, IsIso.inv_id,
      Category.comp_id]
    rw [derivedHomOfHomology_naturality_source]
    simp [t, Iso.homCongr, injectiveDerivedHomOfHomology]
  exact (Function.Bijective.of_comp_iff' e₂.bijective _).mp h

/-- The specified postcomposition map inverts a quasi-isomorphism between K-injective targets. -/
theorem postcomp_quasiIso (K : CochainComplex C ℤ)
    {I₁ I₂ : CochainComplex C ℤ} [I₁.IsKInjective] [I₂.IsKInjective]
    (g : I₁ ⟶ I₂) [QuasiIso g] :
    QuasiIso (homComplexMap (R := R) (𝟙 K) g) := by
  letI := HasDerivedCategory.standard C
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  let e₁ := injectiveDerivedHomLinearEquiv_self (R := R) K I₁ n
  let e₂ := injectiveDerivedHomLinearEquiv_self (R := R) K I₂ n
  let t := Iso.homCongr (Iso.refl (DerivedCategory.Q.obj K))
    ((shiftFunctor _ n).mapIso (asIso (DerivedCategory.Q.map g)))
  have h : Function.Bijective (fun x ↦ e₂
      (HomologicalComplex.homologyMap (homComplexMap (R := R) (𝟙 K) g) n x)) := by
    convert t.bijective.comp e₁.bijective using 1
    ext x
    simp only [e₁, e₂, injectiveDerivedHomLinearEquiv_self,
      injectiveDerivedHomLinearEquiv_apply, injectiveDerivedHomLinearMap_apply,
      injectiveDerivedHomOfHomology, Functor.map_id, asIso_inv, IsIso.inv_id,
      Category.comp_id]
    rw [derivedHomOfHomology_naturality_target]
    simp [t, Iso.homCongr, injectiveDerivedHomOfHomology]
  exact (Function.Bijective.of_comp_iff' e₂.bijective _).mp h

/-- The maps certified above act on homogeneous cochains by ordinary pre- and postcomposition. -/
theorem homComplexMap_component
    {K₁ K₂ I₁ I₂ : CochainComplex C ℤ} (f : K₂ ⟶ K₁) (g : I₁ ⟶ I₂)
    (n p q : ℤ) (hpq : p + n = q) (z : _root_.CochainComplex.HomComplex.Cochain K₁ I₁ n) :
    (((homComplexMap (R := R) f g).f n).hom z).v p q hpq =
      f.f p ≫ z.v p q hpq ≫ g.f q :=
  _root_.CochainComplex.HomComplex.map_f_apply_v R f g n p q hpq z

end CategoryTheory.CochainComplex.Enriched.Over.RHom
