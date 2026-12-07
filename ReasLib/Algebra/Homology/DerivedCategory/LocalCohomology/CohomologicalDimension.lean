module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

@[expose] public section

open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open CategoryTheory CategoryTheory.DerivedCategory

noncomputable section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

/-- An integer `d ≥ -1` bounds the local cohomology of the regular `A`-module with
support in `I` if every right-adjoint presentation of local cohomology sends `A[0]`
to an object of `DerivedCategory.IsLE d`. -/
def HasDimensionLE (I : Ideal A) (d : ℤ) : Prop :=
  -1 ≤ d ∧
    ∀ (RΓ : DerivedCategory (ModuleCat A) ⥤
        DerivedCategory.IdealPowerTorsion I)
      (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion I ⊣ RΓ),
      (RΓ.obj (ModuleCat.single0 (ModuleCat.of A A))).obj.IsLE d

/-- The defining characterization of a local-cohomological dimension bound. -/
theorem hasDimensionLE_iff (I : Ideal A) (d : ℤ) :
    HasDimensionLE I d ↔
      -1 ≤ d ∧
        ∀ (RΓ : DerivedCategory (ModuleCat A) ⥤
            DerivedCategory.IdealPowerTorsion I)
          (hRΓ : DerivedCategory.IdealPowerTorsion.inclusion I ⊣ RΓ),
          (RΓ.obj (ModuleCat.single0 (ModuleCat.of A A))).obj.IsLE d := by
  rfl

/-- Increasing an integer bound preserves the local-cohomological dimension bound. -/
theorem HasDimensionLE.mono {I : Ideal A} {d e : ℤ} (h : HasDimensionLE I d)
    (hde : d ≤ e) :
    HasDimensionLE I e := by
  refine ⟨h.1.trans hde, ?_⟩
  intro RΓ hRΓ
  letI : (RΓ.obj (ModuleCat.single0 (ModuleCat.of A A))).obj.IsLE d := h.2 RΓ hRΓ
  exact DerivedCategory.TStructure.t.isLE_of_le _ d e hde

/-- A finitely generated ideal has some integer local-cohomological dimension bound. -/
theorem exists_hasDimensionLE (I : Ideal A) (hI : I.FG) :
    ∃ d : ℤ, HasDimensionLE I d := sorry

/-- The local-cohomological dimension of a finitely generated ideal is its least
admissible integer bound. -/
noncomputable def dimension (I : Ideal A) (hI : I.FG) : ℤ :=
  sInf {d : ℤ | HasDimensionLE I d}

/-- The local-cohomological dimension is itself an admissible bound. -/
theorem dimension_spec (I : Ideal A) (hI : I.FG) :
    HasDimensionLE I (dimension I hI) := by
  let S : Set ℤ := {d : ℤ | HasDimensionLE I d}
  have hS : S.Nonempty := by
    obtain ⟨d, hd⟩ := exists_hasDimensionLE I hI
    exact ⟨d, hd⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    intro d hd
    exact hd.1
  have hmem : sInf S ∈ S := Int.csInf_mem hS hS_bdd
  exact hmem

/-- An integer bounds local cohomology exactly when it is at least the
local-cohomological dimension. -/
theorem dimension_le_iff (I : Ideal A) (hI : I.FG) (d : ℤ) :
    dimension I hI ≤ d ↔ HasDimensionLE I d := by
  let S : Set ℤ := {d : ℤ | HasDimensionLE I d}
  have hS : S.Nonempty := by
    obtain ⟨d, hd⟩ := exists_hasDimensionLE I hI
    exact ⟨d, hd⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-1, ?_⟩
    intro d hd
    exact hd.1
  change sInf S ≤ d ↔ HasDimensionLE I d
  constructor
  · intro hle
    exact HasDimensionLE.mono (dimension_spec I hI) hle
  · intro hd
    exact csInf_le hS_bdd hd

/-- The local-cohomological dimension of the sum of two finitely generated ideals
is at most the maximum of `-1` and the sum of their local-cohomological dimensions.
This corrects the empty-support boundary in Stacks, Tag 0ECP: when both ideals
are the unit ideal, their dimensions and the dimension of their sum are `-1`. -/
theorem dimension_sup_le (I J : Ideal A) (hI : I.FG) (hJ : J.FG) :
    dimension (I ⊔ J) (Submodule.FG.sup hI hJ) ≤
      max (-1) (dimension I hI + dimension J hJ) := sorry

/-- The ordinary additive bound holds when the sum of the dimensions is at least `-1`. -/
theorem dimension_sup_le_add (I J : Ideal A) (hI : I.FG) (hJ : J.FG)
    (hadd : -1 ≤ dimension I hI + dimension J hJ) :
    dimension (I ⊔ J) (Submodule.FG.sup hI hJ) ≤ dimension I hI + dimension J hJ := by
  simpa only [max_eq_right hadd] using dimension_sup_le I J hI hJ

/-- The ordinary additive bound holds exactly when its right-hand side is at least `-1`. -/
theorem dimension_sup_le_add_iff (I J : Ideal A) (hI : I.FG) (hJ : J.FG) :
    dimension (I ⊔ J) (Submodule.FG.sup hI hJ) ≤ dimension I hI + dimension J hJ ↔
      -1 ≤ dimension I hI + dimension J hJ := by
  constructor
  · intro h
    exact (dimension_spec (I ⊔ J) (Submodule.FG.sup hI hJ)).1.trans h
  · exact dimension_sup_le_add I J hI hJ

variable {B : Type u} [CommRing B]

/-- Extension of a finitely generated ideal along a ring homomorphism preserves every
local-cohomological dimension bound. -/
theorem HasDimensionLE.map (f : A →+* B) {I : Ideal A} (hI : I.FG) {d : ℤ}
    (h : HasDimensionLE I d) :
    HasDimensionLE (I.map f) d := sorry

/-- Faithfully flat extension preserves and reflects every local-cohomological dimension
bound of a finitely generated ideal. -/
theorem HasDimensionLE.map_iff_of_faithfullyFlat (f : A →+* B) {I : Ideal A}
    (hI : I.FG) (hf : f.FaithfullyFlat) (d : ℤ) :
    HasDimensionLE (I.map f) d ↔ HasDimensionLE I d := sorry

/-- Extending a finitely generated ideal along a ring homomorphism cannot increase its
local-cohomological dimension. -/
theorem dimension_map_le (f : A →+* B) (I : Ideal A) (hI : I.FG) :
    dimension (I.map f) (hI.map f) ≤ dimension I hI := by
  apply (dimension_le_iff (I.map f) (hI.map f) (dimension I hI)).2
  exact HasDimensionLE.map f hI (dimension_spec I hI)

/-- Faithfully flat extension preserves the local-cohomological dimension of a finitely
generated ideal. -/
theorem dimension_map_eq_of_faithfullyFlat (f : A →+* B) (I : Ideal A)
    (hI : I.FG) (hf : f.FaithfullyFlat) :
    dimension (I.map f) (hI.map f) = dimension I hI := by
  apply le_antisymm (dimension_map_le f I hI)
  apply (dimension_le_iff I hI (dimension (I.map f) (hI.map f))).2
  exact (HasDimensionLE.map_iff_of_faithfullyFlat f hI hf
    (dimension (I.map f) (hI.map f))).1
    (dimension_spec (I.map f) (hI.map f))

open scoped AlgebraicGeometry in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family with the same zero locus as `I` gives an affine cover of its
complement, without requiring a chosen generating family or finite generation of `I`. -/
theorem complement_hasCard_of_zeroLocus_eq {A : Type u} [CommRing A]
    (I : Ideal A) {r : ℕ} (f : Fin r → A)
    (hV : PrimeSpectrum.zeroLocus (Ideal.span (Set.range f) : Set A) =
      PrimeSpectrum.zeroLocus (I : Set A)) :
    AffineOpenCover.HasCard (AlgebraicGeometry.Scheme.idealComplementOpens I).toScheme r := by
  classical
  let U := AlgebraicGeometry.Scheme.idealComplementOpens I
  have hbasic (i : Fin r) : PrimeSpectrum.basicOpen (f i) ≤ U := by
    intro p hp
    change p ∉ PrimeSpectrum.zeroLocus (I : Set A)
    rw [← hV, PrimeSpectrum.zeroLocus_span]
    intro hz
    exact hp (hz (Set.mem_range_self i))
  refine ⟨fun i ↦ U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (f i), ?_, ?_⟩
  · change (⨆ i, U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (f i)) = ⊤
    apply top_unique
    intro p _
    have hp : p.1 ∉ PrimeSpectrum.zeroLocus (I : Set A) := p.2
    rw [← hV, PrimeSpectrum.zeroLocus_span] at hp
    have hnot : ¬ ∀ i, f i ∈ p.1.asIdeal := by
      intro h
      apply hp
      rintro _ ⟨i, rfl⟩
      exact h i
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    apply (AlgebraicGeometry.IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A)
      (f i)).preimage_of_isOpenImmersion U.ι
    simpa only [AlgebraicGeometry.Scheme.Opens.opensRange_ι] using hbasic i

/-- If `Spec A ∖ V(I)` has an affine-open cover indexed by `Fin c`, then the
local-cohomological dimension of `I` is at most `c`. -/
theorem dimension_le_of_complement_hasCard {A : Type u} [CommRing A]
    (I : Ideal A) (hI : I.FG) {c : ℕ}
    (hcover : AffineOpenCover.HasCard (AlgebraicGeometry.Scheme.idealComplementOpens I).toScheme c) :
    dimension I hI ≤ (c : ℤ) := sorry

/-- If `r` elements define the same zero locus as a finitely generated ideal, then its
local-cohomological dimension is at most `r`. -/
theorem dimension_le_of_zeroLocus_eq {A : Type u} [CommRing A]
    (I : Ideal A) (hI : I.FG) {r : ℕ} (f : Fin r → A)
    (hV : PrimeSpectrum.zeroLocus (Ideal.span (Set.range f) : Set A) =
      PrimeSpectrum.zeroLocus (I : Set A)) :
    dimension I hI ≤ (r : ℤ) := by
  exact dimension_le_of_complement_hasCard I hI
    (complement_hasCard_of_zeroLocus_eq I f hV)

/-- The local-cohomological dimension of a finitely generated ideal is at most the
cardinality of any chosen finite generating family. -/
theorem dimension_le_generatorCount {A : Type u} [CommRing A]
    (I : Ideal A) (hI : I.FG) (G : I.FiniteGeneratingFamily) :
    dimension I hI ≤ (G.count : ℤ) := by
  apply dimension_le_of_zeroLocus_eq I hI G.generator
  rw [G.span_eq]

end Ideal.LocalCohomology
