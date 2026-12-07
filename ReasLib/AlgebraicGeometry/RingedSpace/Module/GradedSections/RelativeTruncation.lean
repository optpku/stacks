module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.Grading
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.RingTheory.GradedAlgebra.Veronese.Internal
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Actual truncated section algebras

This file owns the explicit direct-sum assembly used by affine section constructions.  The
assembly takes the actual homogeneous component maps and their unit and multiplication laws; it
does not choose a ring map from an existence statement.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalCategory.isInvertibleObject
open scoped DirectSum

namespace AlgebraicGeometry.RingedSpace.GradedSections

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {X : RingedSpace.{u}} (L : X.Modules)

/-- The actual degree-`d` truncation of a graded source algebra. -/
abbrev actualTruncatedSectionAlgebra (d : ℕ) := GradedRing.Veronese 𝒜 d

/-- The canonical Veronese inclusion followed by a given graded section map.

This compatibility facade is retained for callers that already have a graded section map.  New
affine constructions use `sectionMapOfComponents` below, whose input is the actual family of
homogeneous restrictions rather than a preassembled homomorphism.
-/
noncomputable def actualTruncatedSectionInclusion
    (ψ : 𝒜 →+*ᵍ grading L) (d : ℕ) :
    actualTruncatedSectionAlgebra 𝒜 d →+ ring L :=
  (ψ.toRingHom.comp (GradedRing.Veronese.inclusion 𝒜 d)).toAddMonoidHom

theorem actualTruncatedSectionInclusion_mem
    (ψ : 𝒜 →+*ᵍ grading L) (d n : ℕ) (x : actualTruncatedSectionAlgebra 𝒜 d)
    (hx : x ∈ GradedRing.Veronese.grading 𝒜 d n) :
    actualTruncatedSectionInclusion 𝒜 L ψ d x ∈ grading L (n * d) := by
  exact ψ.map_mem (GradedRing.Veronese.inclusion_mem 𝒜 d hx)

/-- The Veronese inclusion preserves the unit after the section map. -/
theorem actualTruncatedSectionInclusion_map_one
    (ψ : 𝒜 →+*ᵍ grading L) (d : ℕ) :
    actualTruncatedSectionInclusion 𝒜 L ψ d 1 = 1 := by
  change (ψ.toRingHom.comp (GradedRing.Veronese.inclusion 𝒜 d)) 1 = 1
  simp

/-- The Veronese inclusion preserves multiplication after the section map. -/
theorem actualTruncatedSectionInclusion_map_mul
    (ψ : 𝒜 →+*ᵍ grading L) (d : ℕ) (x y : actualTruncatedSectionAlgebra 𝒜 d) :
    actualTruncatedSectionInclusion 𝒜 L ψ d (x * y) =
      actualTruncatedSectionInclusion 𝒜 L ψ d x *
        actualTruncatedSectionInclusion 𝒜 L ψ d y := by
  change ψ.toRingHom ((GradedRing.Veronese.inclusion 𝒜 d) (x * y)) =
    ψ.toRingHom ((GradedRing.Veronese.inclusion 𝒜 d) x) *
      ψ.toRingHom ((GradedRing.Veronese.inclusion 𝒜 d) y)
  rw [map_mul]
  exact ψ.toRingHom.map_mul _ _

/-- The additive map assembled from actual homogeneous component maps. -/
noncomputable def sectionMapAddHom
    (component : ∀ n : ℕ, 𝒜 n →+ degree L n) :
    A →+ ring L :=
  (DirectSum.toAddMonoid (fun n ↦ (DirectSum.of (degree L) n).comp (component n))).comp
    (DirectSum.decomposeRingEquiv 𝒜).toRingHom.toAddMonoidHom

@[simp]
theorem sectionMapAddHom_coe
    (component : ∀ n : ℕ, 𝒜 n →+ degree L n)
    (n : ℕ) (x : 𝒜 n) :
    sectionMapAddHom 𝒜 L component x = DirectSum.of (degree L) n (component n x) := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 (x : A)) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

theorem sectionMapOfComponents_map_mem
    (component : ∀ n : ℕ, 𝒜 n →+ degree L n)
    (n : ℕ) (x : A) (hx : x ∈ 𝒜 n) :
    sectionMapAddHom 𝒜 L component x ∈ grading L n := by
  change ∃ y, DirectSum.of (degree L) n y = sectionMapAddHom 𝒜 L component x
  refine ⟨component n ⟨x, hx⟩, ?_⟩
  change _ = DirectSum.toAddMonoid _ (DirectSum.decompose 𝒜 x)
  rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.toAddMonoid_of]
  rfl

/-- Assemble actual homogeneous restrictions into a graded ring homomorphism.

The only hypotheses are the displayed unit and multiplication laws of the actual components;
the non-Prop data is the explicit direct-sum map above.
-/
noncomputable def sectionMapOfComponents
    (component : ∀ n : ℕ, 𝒜 n →+ degree L n)
    (map_one : sectionMapAddHom 𝒜 L component (1 : A) = 1)
    (map_mul : ∀ x y : A,
      sectionMapAddHom 𝒜 L component (x * y) =
        sectionMapAddHom 𝒜 L component x * sectionMapAddHom 𝒜 L component y) :
    𝒜 →+*ᵍ grading L where
  toRingHom :=
    { toFun := sectionMapAddHom 𝒜 L component
      map_zero' := map_zero (sectionMapAddHom 𝒜 L component)
      map_add' := map_add (sectionMapAddHom 𝒜 L component)
      map_one' := map_one
      map_mul' := map_mul }
  map_mem := by
    intro n x hx
    exact sectionMapOfComponents_map_mem 𝒜 L component n x hx

@[simp]
theorem sectionMapOfComponents_apply
    (component : ∀ n : ℕ, 𝒜 n →+ degree L n)
    (map_one : sectionMapAddHom 𝒜 L component (1 : A) = 1)
    (map_mul : ∀ x y : A,
      sectionMapAddHom 𝒜 L component (x * y) =
        sectionMapAddHom 𝒜 L component x * sectionMapAddHom 𝒜 L component y)
    (x : A) :
    sectionMapOfComponents 𝒜 L component map_one map_mul x =
      sectionMapAddHom 𝒜 L component x := rfl

/-! ### Lower truncations of graded algebra sheaves

The construction in this section keeps the original integer degree labels.  A retained
component is the corresponding component of the source sheaf; a discarded component is the
canonical zero module sheaf.  Thus no replacement of the degree-zero algebra by the base
structure sheaf is made.
-/

open CategoryTheory
open CategoryTheory
open CategoryTheory.Limits
open SheafOfModules
open SheafOfModules.RingedSite
open scoped ZeroObject

universe u' v'

variable {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪' : Sheaf J' CommRingCat.{max u' v'}}

/-- Integer degrees retained by a lower truncation. -/
def gradedTruncationIndex (d₀ : ℕ) (n : ℤ) : Prop := n = 0 ∨ (d₀ : ℤ) ≤ n

theorem gradedTruncationIndex_zero (d₀ : ℕ) : gradedTruncationIndex d₀ 0 := Or.inl rfl

theorem gradedTruncationIndex_add {d₀ : ℕ} {i j : ℤ}
    (hi : gradedTruncationIndex d₀ i) (hj : gradedTruncationIndex d₀ j) :
    gradedTruncationIndex d₀ (i + j) := by
  rcases hi with rfl | hi <;> rcases hj with rfl | hj <;> simp [gradedTruncationIndex] <;> omega

variable (𝒜 : GradedAlgebraSheaf 𝒪' ℤ)

/-- The degreewise module sheaf in the lower truncation. -/
noncomputable def gradedTruncationObj (d₀ : ℕ) (n : ℤ) :
    SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪') := by
  classical
  exact if gradedTruncationIndex d₀ n then 𝒜 n
    else (0 : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪'))

theorem gradedTruncation_obj_retained (d₀ : ℕ) (n : ℤ)
    (h : gradedTruncationIndex d₀ n) : gradedTruncationObj 𝒜 d₀ n = 𝒜 n := by
  classical
  simp [gradedTruncationObj, h]

theorem gradedTruncation_obj_discarded (d₀ : ℕ) (n : ℤ)
    (h : ¬ gradedTruncationIndex d₀ n) :
    gradedTruncationObj 𝒜 d₀ n = 0 := by
  classical
  simp [gradedTruncationObj, h]

section Quasicoherent

variable [∀ U : C', HasWeakSheafify (J'.over U) AddCommGrpCat.{max u' v'}]
variable [∀ U : C', (J'.over U).WEqualsLocallyBijective AddCommGrpCat.{max u' v'}]

/-- The zero module sheaf used by a discarded component is quasi-coherent.  The proof uses the
explicit empty presentation of the zero module from the coefficient-lift infrastructure. -/
theorem gradedTruncation_zero_isQuasicoherent :
    (0 : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')).IsQuasicoherent := by
  exact (SheafOfModules.CoefficientLift.nativeQuasicoherent_iff
    (ringSheaf J' 𝒪') (0 : SheafOfModules.{max u' v', v', u', max u' v'}
      (ringSheaf J' 𝒪'))).mp
    (SheafOfModules.CoefficientLift.nativeQuasicoherent_zero (ringSheaf J' 𝒪'))

/-- A retained truncation component inherits quasi-coherence from the corresponding source
component. -/
theorem gradedTruncationObj_isQuasicoherent_retained
    (hqc : 𝒜.IsQuasicoherent) (d₀ : ℕ) (n : ℤ)
    (hn : gradedTruncationIndex d₀ n) :
    (gradedTruncationObj 𝒜 d₀ n).IsQuasicoherent := by
  rw [gradedTruncation_obj_retained 𝒜 d₀ n hn]
  exact hqc n

/-- A discarded truncation component is quasi-coherent because it is the canonical zero module
sheaf. -/
theorem gradedTruncationObj_isQuasicoherent_discarded
    (d₀ : ℕ) (n : ℤ) (hn : ¬ gradedTruncationIndex d₀ n) :
    (gradedTruncationObj 𝒜 d₀ n).IsQuasicoherent := by
  rw [gradedTruncation_obj_discarded 𝒜 d₀ n hn]
  exact gradedTruncation_zero_isQuasicoherent

/-- Every component of a lower truncation is quasi-coherent when every source component is. -/
theorem gradedTruncationObj_isQuasicoherent
    (hqc : 𝒜.IsQuasicoherent) (d₀ : ℕ) (n : ℤ) :
    (gradedTruncationObj 𝒜 d₀ n).IsQuasicoherent := by
  by_cases hn : gradedTruncationIndex d₀ n
  · exact gradedTruncationObj_isQuasicoherent_retained 𝒜 hqc d₀ n hn
  · exact gradedTruncationObj_isQuasicoherent_discarded 𝒜 d₀ n hn

/-- The canonical homogeneous inclusion has quasi-coherent source and target components. -/
theorem gradedTruncationInclusion_quasicoherent
    (hqc : 𝒜.IsQuasicoherent) (d₀ : ℕ) (n : ℤ) :
    (gradedTruncationObj 𝒜 d₀ n).IsQuasicoherent ∧ (𝒜 n).IsQuasicoherent := by
  exact ⟨gradedTruncationObj_isQuasicoherent 𝒜 hqc d₀ n, hqc n⟩

end Quasicoherent

/-- The degree-zero unit, transported across the retained zero component. -/
noncomputable def gradedTruncationOne (d₀ : ℕ) (U : C'ᵒᵖ) :
    (gradedTruncationObj 𝒜 d₀ 0).val.obj U := by
  classical
  unfold gradedTruncationObj
  rw [if_pos (gradedTruncationIndex_zero d₀)]
  exact 𝒜.one U

/-- The restriction map of a truncated component; it is the map of the canonical component
sheaf (and hence inherits the sheaf identity and composition laws). -/
abbrev gradedTruncationRestriction (d₀ : ℕ) (n : ℤ) {U V : C'ᵒᵖ} (f : U ⟶ V) :=
  (gradedTruncationObj 𝒜 d₀ n).val.map f

/-- The canonical degreewise multiplication on the truncated sheaves. -/
noncomputable def gradedTruncationMul (d₀ : ℕ) (U : C'ᵒᵖ) (n m : ℤ) :
    (gradedTruncationObj 𝒜 d₀ n).val.obj U →ₗ[𝒪'.obj.obj U]
      (gradedTruncationObj 𝒜 d₀ m).val.obj U →ₗ[𝒪'.obj.obj U]
        (gradedTruncationObj 𝒜 d₀ (n + m)).val.obj U := by
  classical
  by_cases hn : gradedTruncationIndex d₀ n
  · by_cases hm : gradedTruncationIndex d₀ m
    · have hnm : gradedTruncationIndex d₀ (n + m) :=
        gradedTruncationIndex_add hn hm
      have hn' : gradedTruncationObj 𝒜 d₀ n = 𝒜 n := by
        simp [gradedTruncationObj, hn]
      have hm' : gradedTruncationObj 𝒜 d₀ m = 𝒜 m := by
        simp [gradedTruncationObj, hm]
      have hnm' : gradedTruncationObj 𝒜 d₀ (n + m) = 𝒜 (n + m) := by
        simp [gradedTruncationObj, hnm]
      rw [hn', hm', hnm']
      exact 𝒜.mul U n m
    · have hn' : gradedTruncationObj 𝒜 d₀ n = 𝒜 n := by
        simp [gradedTruncationObj, hn]
      rw [hn']
      exact
        (0 : (𝒜 n).val.obj U →ₗ[𝒪'.obj.obj U]
          (gradedTruncationObj 𝒜 d₀ m).val.obj U →ₗ[𝒪'.obj.obj U]
            (gradedTruncationObj 𝒜 d₀ (n + m)).val.obj U)
  · have hn' : gradedTruncationObj 𝒜 d₀ n = 0 := by
      simp [gradedTruncationObj, hn]
    rw [hn']
    exact
      (0 : (0 : SheafOfModules (ringSheaf J' 𝒪')).val.obj U →ₗ[𝒪'.obj.obj U]
        (gradedTruncationObj 𝒜 d₀ m).val.obj U →ₗ[𝒪'.obj.obj U]
          (gradedTruncationObj 𝒜 d₀ (n + m)).val.obj U)

-- Transport computations are proved for arbitrary module sheaves first; this avoids
-- simplifying dependent section types underneath the truncation's `if` expressions.
private theorem gradedTruncation_cast_id
    {M N : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (h : M = N) :
    (by rw [h]; exact 𝟙 N : M ⟶ N) = eqToHom h := by
  subst N
  rfl

private theorem gradedTruncation_cast_zero
    {M M' N : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (h : M = M') :
    (by rw [h]; exact (0 : M' ⟶ N) : M ⟶ N) = 0 := by
  subst M'
  rfl

private theorem gradedTruncation_cast_section
    {M N : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (h : M = N) (U : C'ᵒᵖ) (x : N.val.obj U) :
    (((eqToHom h).val.app U).hom) (by rw [h]; exact x : M.val.obj U) = x := by
  subst N
  rfl

private theorem gradedTruncation_cast_mul
    {M N P M' N' P' :
      SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (hM : M = M') (hN : N = N') (hP : P = P') (U : C'ᵒᵖ)
    (μ : M'.val.obj U →ₗ[𝒪'.obj.obj U] N'.val.obj U →ₗ[𝒪'.obj.obj U] P'.val.obj U)
    (a : M.val.obj U) (b : N.val.obj U) :
    (((eqToHom hP).val.app U).hom)
        ((by rw [hM, hN, hP]; exact μ :
          M.val.obj U →ₗ[𝒪'.obj.obj U] N.val.obj U →ₗ[𝒪'.obj.obj U] P.val.obj U) a b) =
      μ ((((eqToHom hM).val.app U).hom) a) ((((eqToHom hN).val.app U).hom) b) := by
  subst M'
  subst N'
  subst P'
  rfl

private theorem gradedTruncation_cast_mul_zero
    {M M' N P : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (h : M = M') (U : C'ᵒᵖ) :
    (by rw [h]; exact (0 : M'.val.obj U →ₗ[𝒪'.obj.obj U]
      N.val.obj U →ₗ[𝒪'.obj.obj U] P.val.obj U) :
      M.val.obj U →ₗ[𝒪'.obj.obj U] N.val.obj U →ₗ[𝒪'.obj.obj U] P.val.obj U) = 0 := by
  subst M'
  rfl

private theorem gradedTruncation_eqToHom_injective
    {M N : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')}
    (h : M = N) (U : C'ᵒᵖ) :
    Function.Injective (((eqToHom h).val.app U).hom) := by
  subst N
  intro a b hab
  exact hab

/-- A product with a discarded left component is the zero linear map. -/
theorem gradedTruncationMul_discarded_left (d₀ : ℕ) (U : C'ᵒᵖ) (n m : ℤ)
    (hn : ¬ gradedTruncationIndex d₀ n) : gradedTruncationMul 𝒜 d₀ U n m = 0 := by
  classical
  unfold gradedTruncationMul
  rw [dif_neg hn]
  exact gradedTruncation_cast_mul_zero (gradedTruncation_obj_discarded 𝒜 d₀ n hn) U

/-- A product with a discarded right component is the zero linear map. -/
theorem gradedTruncationMul_discarded_right (d₀ : ℕ) (U : C'ᵒᵖ) (n m : ℤ)
    (hm : ¬ gradedTruncationIndex d₀ m) : gradedTruncationMul 𝒜 d₀ U n m = 0 := by
  classical
  by_cases hn : gradedTruncationIndex d₀ n
  · unfold gradedTruncationMul
    rw [dif_pos hn, dif_neg hm]
    exact gradedTruncation_cast_mul_zero (gradedTruncation_obj_retained 𝒜 d₀ n hn) U
  · exact gradedTruncationMul_discarded_left 𝒜 d₀ U n m hn

private theorem gradedTruncation_zero_val
    (M N : SheafOfModules.{max u' v', v', u', max u' v'} (ringSheaf J' 𝒪')) :
    (0 : M ⟶ N).val = 0 := rfl

/-- The degreewise canonical inclusion from the truncated sheaf to the original sheaf. -/
noncomputable def gradedTruncationInclusionHom (d₀ : ℕ) (n : ℤ) :
    gradedTruncationObj 𝒜 d₀ n ⟶ 𝒜 n := by
  classical
  by_cases h : gradedTruncationIndex d₀ n
  · simpa [gradedTruncationObj, h] using (𝟙 (𝒜 n))
  · simpa [gradedTruncationObj, h] using
      (0 : (0 : SheafOfModules (ringSheaf J' 𝒪')) ⟶ 𝒜 n)

/-- On a retained component, inclusion is the canonical equality morphism. -/
theorem gradedTruncationInclusionHom_retained (d₀ : ℕ) (n : ℤ)
    (hn : gradedTruncationIndex d₀ n) :
    gradedTruncationInclusionHom 𝒜 d₀ n =
      eqToHom (gradedTruncation_obj_retained 𝒜 d₀ n hn) := by
  classical
  unfold gradedTruncationInclusionHom
  rw [dif_pos hn]
  exact gradedTruncation_cast_id (gradedTruncation_obj_retained 𝒜 d₀ n hn)

/-- On a discarded component, inclusion is the zero morphism. -/
theorem gradedTruncationInclusionHom_discarded (d₀ : ℕ) (n : ℤ)
    (hn : ¬ gradedTruncationIndex d₀ n) : gradedTruncationInclusionHom 𝒜 d₀ n = 0 := by
  classical
  unfold gradedTruncationInclusionHom
  rw [dif_neg hn]
  exact gradedTruncation_cast_zero (gradedTruncation_obj_discarded 𝒜 d₀ n hn)

/-- The homogeneous inclusions commute with the actual restriction maps. -/
theorem gradedTruncationInclusion_restriction (d₀ : ℕ) (n : ℤ)
    {U V : C'ᵒᵖ} (f : U ⟶ V) (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) :
    (((gradedTruncationInclusionHom 𝒜 d₀ n).val.app V).hom)
        ((gradedTruncationRestriction 𝒜 d₀ n f).hom a) =
      ((𝒜 n).val.map f).hom
        ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a) :=
  PresheafOfModules.naturality_apply (gradedTruncationInclusionHom 𝒜 d₀ n).val f a

theorem gradedTruncationInclusion_map_one (d₀ : ℕ) (U : C'ᵒᵖ) :
    (((gradedTruncationInclusionHom 𝒜 d₀ 0).val.app U).hom)
      (gradedTruncationOne 𝒜 d₀ U) = 𝒜.one U := by
  rw [gradedTruncationInclusionHom_retained 𝒜 d₀ 0 (gradedTruncationIndex_zero d₀)]
  exact gradedTruncation_cast_section
    (gradedTruncation_obj_retained 𝒜 d₀ 0 (gradedTruncationIndex_zero d₀)) U (𝒜.one U)

theorem gradedTruncationInclusion_map_mul (d₀ : ℕ) (U : C'ᵒᵖ) (n m : ℤ)
    (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U)
    (b : (gradedTruncationObj 𝒜 d₀ m).val.obj U) :
    (((gradedTruncationInclusionHom 𝒜 d₀ (n + m)).val.app U).hom)
        (gradedTruncationMul 𝒜 d₀ U n m a b) =
      𝒜.mul U n m
        ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a)
        ((((gradedTruncationInclusionHom 𝒜 d₀ m).val.app U).hom) b) := by
  classical
  by_cases hn : gradedTruncationIndex d₀ n
  · by_cases hm : gradedTruncationIndex d₀ m
    · rw [gradedTruncationInclusionHom_retained 𝒜 d₀ n hn,
        gradedTruncationInclusionHom_retained 𝒜 d₀ m hm,
        gradedTruncationInclusionHom_retained 𝒜 d₀ (n + m)
          (gradedTruncationIndex_add hn hm)]
      unfold gradedTruncationMul
      rw [dif_pos hn, dif_pos hm]
      exact gradedTruncation_cast_mul
        (gradedTruncation_obj_retained 𝒜 d₀ n hn)
        (gradedTruncation_obj_retained 𝒜 d₀ m hm)
        (gradedTruncation_obj_retained 𝒜 d₀ (n + m) (gradedTruncationIndex_add hn hm))
        U (𝒜.mul U n m) a b
    · rw [gradedTruncationMul_discarded_right 𝒜 d₀ U n m hm,
        gradedTruncationInclusionHom_discarded 𝒜 d₀ m hm]
      simp only [LinearMap.zero_apply, map_zero, gradedTruncation_zero_val,
        PresheafOfModules.zero_app, ModuleCat.hom_zero]
  · rw [gradedTruncationMul_discarded_left 𝒜 d₀ U n m hn,
      gradedTruncationInclusionHom_discarded 𝒜 d₀ n hn]
    simp only [LinearMap.zero_apply, map_zero, gradedTruncation_zero_val,
      PresheafOfModules.zero_app, ModuleCat.hom_zero]

/-- The canonical inclusion is injective on every local homogeneous component. -/
theorem gradedTruncationInclusionHom_injective (d₀ : ℕ) (U : C'ᵒᵖ) (n : ℤ) :
    Function.Injective (((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) := by
  classical
  by_cases hn : gradedTruncationIndex d₀ n
  · rw [gradedTruncationInclusionHom_retained 𝒜 d₀ n hn]
    exact gradedTruncation_eqToHom_injective (gradedTruncation_obj_retained 𝒜 d₀ n hn) U
  · have hz : gradedTruncationObj 𝒜 d₀ n = 0 := by
      simp [gradedTruncationObj, hn]
    have hid : (𝟙 (gradedTruncationObj 𝒜 d₀ n)) = 0 := by
      rw [hz]
      exact (isZero_zero _).eq_of_src _ _
    have eq_zero (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) : a = 0 := by
      have h := congrArg
        (fun f : gradedTruncationObj 𝒜 d₀ n ⟶ gradedTruncationObj 𝒜 d₀ n ↦
          ((f.val.app U).hom) a) hid
      change a = (0 : (gradedTruncationObj 𝒜 d₀ n).val.obj U →ₗ[𝒪'.obj.obj U]
        (gradedTruncationObj 𝒜 d₀ n).val.obj U) a at h
      simpa using h
    intro a b _
    exact (eq_zero a).trans (eq_zero b).symm

/-- The homogeneous inclusions also reflect equality across equal degree labels. -/
theorem gradedTruncationInclusionHom_heq (d₀ : ℕ) (U : C'ᵒᵖ) {n m : ℤ}
    (h : n = m) (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U)
    (b : (gradedTruncationObj 𝒜 d₀ m).val.obj U)
    (hab : HEq ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a)
      ((((gradedTruncationInclusionHom 𝒜 d₀ m).val.app U).hom) b)) : HEq a b := by
  subst m
  exact heq_of_eq (gradedTruncationInclusionHom_injective 𝒜 d₀ U n (eq_of_heq hab))

set_option backward.isDefEq.respectTransparency false in
theorem gradedTruncation_map_one (d₀ : ℕ) {U V : C'ᵒᵖ} (f : U ⟶ V) :
    ((gradedTruncationObj 𝒜 d₀ 0).val.map f).hom
      (gradedTruncationOne 𝒜 d₀ U) = gradedTruncationOne 𝒜 d₀ V := by
  apply gradedTruncationInclusionHom_injective 𝒜 d₀ V 0
  simpa only [gradedTruncationInclusion_restriction, gradedTruncationInclusion_map_one] using
    𝒜.map_one f

set_option backward.isDefEq.respectTransparency false in
theorem gradedTruncation_map_mul (d₀ : ℕ) {U V : C'ᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U)
    (b : (gradedTruncationObj 𝒜 d₀ m).val.obj U) :
    ((gradedTruncationObj 𝒜 d₀ (n + m)).val.map f).hom
        (gradedTruncationMul 𝒜 d₀ U n m a b) =
      gradedTruncationMul 𝒜 d₀ V n m
        (((gradedTruncationObj 𝒜 d₀ n).val.map f).hom a)
        (((gradedTruncationObj 𝒜 d₀ m).val.map f).hom b) := by
  apply gradedTruncationInclusionHom_injective 𝒜 d₀ V (n + m)
  simpa only [gradedTruncationInclusion_restriction, gradedTruncationInclusion_map_mul] using
    𝒜.map_mul f n m
      ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a)
      ((((gradedTruncationInclusionHom 𝒜 d₀ m).val.app U).hom) b)

theorem gradedTruncation_mul_assoc (d₀ : ℕ) (U : C'ᵒᵖ) (i j k : ℤ)
    (a : (gradedTruncationObj 𝒜 d₀ i).val.obj U)
    (b : (gradedTruncationObj 𝒜 d₀ j).val.obj U)
    (c : (gradedTruncationObj 𝒜 d₀ k).val.obj U) :
    HEq (gradedTruncationMul 𝒜 d₀ U (i + j) k
      (gradedTruncationMul 𝒜 d₀ U i j a b) c)
      (gradedTruncationMul 𝒜 d₀ U i (j + k) a
        (gradedTruncationMul 𝒜 d₀ U j k b c)) := by
  apply gradedTruncationInclusionHom_heq 𝒜 d₀ U (add_assoc i j k)
  simpa only [gradedTruncationInclusion_map_mul] using
    𝒜.mul_assoc U i j k
      ((((gradedTruncationInclusionHom 𝒜 d₀ i).val.app U).hom) a)
      ((((gradedTruncationInclusionHom 𝒜 d₀ j).val.app U).hom) b)
      ((((gradedTruncationInclusionHom 𝒜 d₀ k).val.app U).hom) c)

theorem gradedTruncation_one_mul (d₀ : ℕ) (U : C'ᵒᵖ) (n : ℤ)
    (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) :
    HEq (gradedTruncationMul 𝒜 d₀ U 0 n (gradedTruncationOne 𝒜 d₀ U) a) a := by
  apply gradedTruncationInclusionHom_heq 𝒜 d₀ U (zero_add n)
  simpa only [gradedTruncationInclusion_map_mul, gradedTruncationInclusion_map_one] using
    𝒜.one_mul U n ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a)

theorem gradedTruncation_mul_one (d₀ : ℕ) (U : C'ᵒᵖ) (n : ℤ)
    (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) :
    HEq (gradedTruncationMul 𝒜 d₀ U n 0 a (gradedTruncationOne 𝒜 d₀ U)) a := by
  apply gradedTruncationInclusionHom_heq 𝒜 d₀ U (add_zero n)
  simpa only [gradedTruncationInclusion_map_mul, gradedTruncationInclusion_map_one] using
    𝒜.mul_one U n ((((gradedTruncationInclusionHom 𝒜 d₀ n).val.app U).hom) a)

/-- The lower-truncated graded algebra sheaf, with the original integer degrees. -/
noncomputable def gradedTruncation (d₀ : ℕ) : GradedAlgebraSheaf 𝒪' ℤ where
  obj := gradedTruncationObj 𝒜 d₀
  one := gradedTruncationOne 𝒜 d₀
  mul := gradedTruncationMul 𝒜 d₀
  map_one := gradedTruncation_map_one 𝒜 d₀
  map_mul := gradedTruncation_map_mul 𝒜 d₀
  mul_assoc := gradedTruncation_mul_assoc 𝒜 d₀
  one_mul := gradedTruncation_one_mul 𝒜 d₀
  mul_one := gradedTruncation_mul_one 𝒜 d₀

section Quasicoherent

variable [∀ U : C', HasWeakSheafify (J'.over U) AddCommGrpCat.{max u' v'}]
variable [∀ U : C', (J'.over U).WEqualsLocallyBijective AddCommGrpCat.{max u' v'}]

/-- The lower-truncated graded algebra sheaf is quasi-coherent componentwise. -/
theorem gradedTruncation_isQuasicoherent
    (hqc : 𝒜.IsQuasicoherent) (d₀ : ℕ) :
    (gradedTruncation 𝒜 d₀).IsQuasicoherent := by
  intro n
  exact gradedTruncationObj_isQuasicoherent 𝒜 hqc d₀ n

end Quasicoherent

/-- The canonical graded-algebra inclusion of a lower truncation into its source. -/
noncomputable def gradedTruncationInclusion (d₀ : ℕ) :
    GradedAlgebraSheaf.Hom (gradedTruncation 𝒜 d₀) 𝒜 where
  hom := gradedTruncationInclusionHom 𝒜 d₀
  map_one := gradedTruncationInclusion_map_one 𝒜 d₀
  map_mul := gradedTruncationInclusion_map_mul 𝒜 d₀

section Quasicoherent

variable [∀ U : C', HasWeakSheafify (J'.over U) AddCommGrpCat.{max u' v'}]
variable [∀ U : C', (J'.over U).WEqualsLocallyBijective AddCommGrpCat.{max u' v'}]

/-- The canonical graded inclusion has quasi-coherent source and target algebras, componentwise. -/
theorem gradedTruncationInclusion_isQuasicoherent
    (hqc : 𝒜.IsQuasicoherent) (d₀ : ℕ) :
    (gradedTruncation 𝒜 d₀).IsQuasicoherent ∧ 𝒜.IsQuasicoherent := by
  exact ⟨gradedTruncation_isQuasicoherent 𝒜 hqc d₀, hqc⟩

end Quasicoherent

@[simp] theorem gradedTruncationInclusion_component (d₀ : ℕ) (n : ℤ) :
    (gradedTruncationInclusion 𝒜 d₀).hom n = gradedTruncationInclusionHom 𝒜 d₀ n := rfl

/-- Lower truncation kills every negative sheaf component, also when the cutoff is zero. -/
theorem gradedTruncation_obj_neg (d₀ : ℕ) {n : ℤ} (hn : n < 0) :
    gradedTruncationObj 𝒜 d₀ n = 0 := by
  apply gradedTruncation_obj_discarded
  unfold gradedTruncationIndex
  omega

/-- Negative local sections are explicitly zero. -/
theorem gradedTruncation_section_neg (d₀ : ℕ) (U : C'ᵒᵖ) {n : ℤ} (hn : n < 0)
    (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) : a = 0 := by
  apply gradedTruncationInclusionHom_injective 𝒜 d₀ U n
  rw [gradedTruncationInclusionHom_discarded 𝒜 d₀ n (by
    unfold gradedTruncationIndex; omega)]
  simp only [gradedTruncation_zero_val, PresheafOfModules.zero_app, ModuleCat.hom_zero,
    LinearMap.zero_apply]

@[simp] theorem gradedTruncationRestriction_neg (d₀ : ℕ) {n : ℤ} (hn : n < 0)
    {U V : C'ᵒᵖ} (f : U ⟶ V) (a : (gradedTruncationObj 𝒜 d₀ n).val.obj U) :
    (gradedTruncationRestriction 𝒜 d₀ n f).hom a = 0 :=
  gradedTruncation_section_neg 𝒜 d₀ V hn _

@[simp] theorem gradedTruncationMul_neg_left (d₀ : ℕ) (U : C'ᵒᵖ) {n m : ℤ} (hn : n < 0) :
    gradedTruncationMul 𝒜 d₀ U n m = 0 := by
  apply gradedTruncationMul_discarded_left
  unfold gradedTruncationIndex
  omega

@[simp] theorem gradedTruncationMul_neg_right (d₀ : ℕ) (U : C'ᵒᵖ) {n m : ℤ} (hm : m < 0) :
    gradedTruncationMul 𝒜 d₀ U n m = 0 := by
  apply gradedTruncationMul_discarded_right
  unfold gradedTruncationIndex
  omega

/-- A prescribed coefficient map produces scalars in the retained degree-zero algebra;
the degree-zero module sheaf itself is not replaced by the structure sheaf. -/
noncomputable def gradedTruncationScalarWith (d₀ : ℕ) (U : C'ᵒᵖ)
    {R' : Type*} [CommRing R'] (φ : R' →+* 𝒪'.obj.obj U) (r : R') :
    (gradedTruncationObj 𝒜 d₀ 0).val.obj U := φ r • gradedTruncationOne 𝒜 d₀ U

@[simp] theorem gradedTruncationScalarWith_one (d₀ : ℕ) (U : C'ᵒᵖ)
    {R' : Type*} [CommRing R'] (φ : R' →+* 𝒪'.obj.obj U) :
    gradedTruncationScalarWith 𝒜 d₀ U φ 1 = gradedTruncationOne 𝒜 d₀ U := by
  simp only [gradedTruncationScalarWith, map_one, _root_.one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem gradedTruncationScalarWith_mul (d₀ : ℕ) (U : C'ᵒᵖ)
    {R' : Type*} [CommRing R'] (φ : R' →+* 𝒪'.obj.obj U) (r s : R') :
    gradedTruncationScalarWith 𝒜 d₀ U φ (r * s) =
      gradedTruncationMul 𝒜 d₀ U 0 0 (gradedTruncationScalarWith 𝒜 d₀ U φ r)
        (gradedTruncationScalarWith 𝒜 d₀ U φ s) := by
  simp only [gradedTruncationScalarWith, map_mul, map_smul, LinearMap.smul_apply,
    eq_of_heq (gradedTruncation_one_mul 𝒜 d₀ U 0 (gradedTruncationOne 𝒜 d₀ U)),
    _root_.smul_smul]
  rw [_root_.mul_comm (φ r) (φ s)] <;> rfl

theorem gradedTruncationInclusion_scalarWith (d₀ : ℕ) (U : C'ᵒᵖ)
    {R' : Type*} [CommRing R'] (φ : R' →+* 𝒪'.obj.obj U) (r : R') :
    (((gradedTruncationInclusionHom 𝒜 d₀ 0).val.app U).hom)
        (gradedTruncationScalarWith 𝒜 d₀ U φ r) = φ r • 𝒜.one U := by
  simp only [gradedTruncationScalarWith, map_smul, gradedTruncationInclusion_map_one]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction uses the chosen coefficient maps and their displayed compatibility. -/
theorem gradedTruncationScalarWith_restriction (d₀ : ℕ) {U V : C'ᵒᵖ} (f : U ⟶ V)
    {R' : Type*} [CommRing R'] (φU : R' →+* 𝒪'.obj.obj U) (φV : R' →+* 𝒪'.obj.obj V)
    (r : R') (hφ : 𝒪'.obj.map f (φU r) = φV r) :
    (gradedTruncationRestriction 𝒜 d₀ 0 f).hom (gradedTruncationScalarWith 𝒜 d₀ U φU r) =
      gradedTruncationScalarWith 𝒜 d₀ V φV r := by
  change (gradedTruncationObj 𝒜 d₀ 0).val.map f
    (φU r • gradedTruncationOne 𝒜 d₀ U) = φV r • gradedTruncationOne 𝒜 d₀ V
  rw [PresheafOfModules.map_smul, gradedTruncation_map_one]
  rw [show (ringSheaf J' 𝒪').obj.map f (φU r) = φV r from hφ]

end AlgebraicGeometry.RingedSpace.GradedSections

/-! ## Actual lower truncations

The Veronese facade above keeps its historical meaning.  The definitions below use the full
family of degrees `0` and `d₀ ≤ n`; in particular they retain the degree-`d₀ + 1` piece.
-/

namespace AlgebraicGeometry.RingedSpace.GradedSections

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The degrees occurring in a lower truncation. -/
def actualTruncationIndex (d₀ n : ℕ) : Prop := n = 0 ∨ d₀ ≤ n

/-- The subtype of degrees retained by a lower truncation. -/
abbrev ActualTruncationIndex (d₀ : ℕ) := {n : ℕ // actualTruncationIndex d₀ n}

instance (d₀ : ℕ) : Zero (ActualTruncationIndex d₀) :=
  ⟨⟨0, Or.inl rfl⟩⟩

instance (d₀ : ℕ) : Add (ActualTruncationIndex d₀) :=
  ⟨fun m n ↦ ⟨m.1 + n.1, by
    rcases m.2 with hm | hm <;> rcases n.2 with hn | hn
    · left; omega
    · right; omega
    · right; omega
    · right; omega⟩⟩

theorem actualTruncationIndex_zero (d₀ : ℕ) : (0 : ActualTruncationIndex d₀).1 = 0 := rfl

theorem actualTruncationIndex_add_assoc (d₀ : ℕ)
    (i j k : ActualTruncationIndex d₀) : i + j + k = i + (j + k) := by
  apply Subtype.ext
  exact Nat.add_assoc _ _ _

instance (d₀ : ℕ) : AddMonoid (ActualTruncationIndex d₀) where
  add_assoc := actualTruncationIndex_add_assoc d₀
  zero_add := by intro i; apply Subtype.ext; exact Nat.zero_add _
  add_zero := by intro i; apply Subtype.ext; exact Nat.add_zero _
  nsmul := nsmulRec
  nsmul_zero := by intro i; rfl
  nsmul_succ := by intro n i; rfl

instance (d₀ : ℕ) : AddCommMonoid (ActualTruncationIndex d₀) where
  add_comm := by intro i j; apply Subtype.ext; exact Nat.add_comm _ _

namespace ActualTruncation

abbrev degree (d₀ : ℕ) (i : ActualTruncationIndex d₀) : Type u := 𝒜 i.1

/-- The actual lower-truncated algebra, as a direct sum of all retained pieces. -/
abbrev algebra (d₀ : ℕ) : Type u := ⨁ i : ActualTruncationIndex d₀, degree 𝒜 d₀ i

abbrev one (d₀ : ℕ) : degree 𝒜 d₀ 0 :=
  (1 : 𝒜 0)

abbrev mul (d₀ : ℕ) (i j : ActualTruncationIndex d₀) :
    degree 𝒜 d₀ i → degree 𝒜 d₀ j → degree 𝒜 d₀ (i + j) :=
  fun x y ↦ Eq.mp (congrArg (fun n : ℕ ↦ (𝒜 n : Type u)) (rfl : i.1 + j.1 = (i + j).1))
    ⟨(x : A) * (y : A), SetLike.mul_mem_graded x.property y.property⟩

theorem mul_zero (d₀ : ℕ) {i j : ActualTruncationIndex d₀} (x : degree 𝒜 d₀ i) :
    mul 𝒜 d₀ i j x (0 : degree 𝒜 d₀ j) = 0 := by
  apply Subtype.ext
  simp [mul]

theorem zero_mul (d₀ : ℕ) {i j : ActualTruncationIndex d₀} (y : degree 𝒜 d₀ j) :
    mul 𝒜 d₀ i j (0 : degree 𝒜 d₀ i) y = 0 := by
  apply Subtype.ext
  simp [mul]

theorem mul_add (d₀ : ℕ) {i j : ActualTruncationIndex d₀}
    (x : degree 𝒜 d₀ i) (y z : degree 𝒜 d₀ j) :
    mul 𝒜 d₀ i j x (y + z) = mul 𝒜 d₀ i j x y + mul 𝒜 d₀ i j x z := by
  apply Subtype.ext
  exact _root_.mul_add _ _ _

theorem add_mul (d₀ : ℕ) {i j : ActualTruncationIndex d₀}
    (x y : degree 𝒜 d₀ i) (z : degree 𝒜 d₀ j) :
    mul 𝒜 d₀ i j (x + y) z = mul 𝒜 d₀ i j x z + mul 𝒜 d₀ i j y z := by
  apply Subtype.ext
  exact _root_.add_mul _ _ _

noncomputable instance instGOne (d₀ : ℕ) : GradedMonoid.GOne (degree 𝒜 d₀) where
  one := one 𝒜 d₀

noncomputable instance instGNonUnitalNonAssocSemiring (d₀ : ℕ) :
    DirectSum.GNonUnitalNonAssocSemiring (degree 𝒜 d₀) where
  mul := fun {i j} x y ↦ mul 𝒜 d₀ i j x y
  mul_zero := mul_zero 𝒜 d₀
  zero_mul := zero_mul 𝒜 d₀
  mul_add := mul_add 𝒜 d₀
  add_mul := add_mul 𝒜 d₀

theorem one_mul (d₀ : ℕ) (x : GradedMonoid (degree 𝒜 d₀)) :
    (1 : GradedMonoid (degree 𝒜 d₀)) * x = x := by
  rcases x with ⟨i, x⟩
  exact Sigma.subtype_ext (zero_add i) (_root_.one_mul (x : A))

theorem mul_one (d₀ : ℕ) (x : GradedMonoid (degree 𝒜 d₀)) :
    x * (1 : GradedMonoid (degree 𝒜 d₀)) = x := by
  rcases x with ⟨i, x⟩
  exact Sigma.subtype_ext (add_zero i) (_root_.mul_one (x : A))

theorem mul_assoc (d₀ : ℕ) (x y z : GradedMonoid (degree 𝒜 d₀)) :
    x * y * z = x * (y * z) := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  rcases z with ⟨k, z⟩
  exact Sigma.subtype_ext (add_assoc i j k) (_root_.mul_assoc (x : A) (y : A) (z : A))

theorem gnpow_zero (d₀ : ℕ) (x : GradedMonoid (degree 𝒜 d₀)) :
    GradedMonoid.mk _ (GradedMonoid.GMonoid.gnpowRec 0 x.snd) = 1 := by
  exact GradedMonoid.GMonoid.gnpowRec_zero x

theorem gnpow_succ (d₀ n : ℕ) (x : GradedMonoid (degree 𝒜 d₀)) :
    GradedMonoid.mk _ (GradedMonoid.GMonoid.gnpowRec n.succ x.snd) =
      GradedMonoid.mk _ (GradedMonoid.GMonoid.gnpowRec n x.snd) * x := by
  exact GradedMonoid.GMonoid.gnpowRec_succ n x

noncomputable instance instGMonoid (d₀ : ℕ) : GradedMonoid.GMonoid (degree 𝒜 d₀) where
  one_mul := one_mul 𝒜 d₀
  mul_one := mul_one 𝒜 d₀
  mul_assoc := mul_assoc 𝒜 d₀
  gnpow_zero' := gnpow_zero 𝒜 d₀
  gnpow_succ' := gnpow_succ 𝒜 d₀

theorem mul_comm (d₀ : ℕ) (x y : GradedMonoid (degree 𝒜 d₀)) : x * y = y * x := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  exact Sigma.subtype_ext (add_comm i j) (_root_.mul_comm (x : A) (y : A))

noncomputable instance instGCommMonoid (d₀ : ℕ) :
    GradedMonoid.GCommMonoid (degree 𝒜 d₀) where
  mul_comm := mul_comm 𝒜 d₀

theorem natCast_zero (d₀ : ℕ) : (0 : ℕ) • one 𝒜 d₀ = 0 := zero_nsmul _
theorem natCast_succ (d₀ n : ℕ) : (n + 1) • one 𝒜 d₀ = n • one 𝒜 d₀ + one 𝒜 d₀ := by
  simpa using succ_nsmul (one 𝒜 d₀) n
theorem intCast_ofNat (d₀ n : ℕ) : (n : ℤ) • one 𝒜 d₀ = n • one 𝒜 d₀ := natCast_zsmul _ _
theorem intCast_negSucc (d₀ n : ℕ) : Int.negSucc n • one 𝒜 d₀ = -((n + 1) • one 𝒜 d₀) := negSucc_zsmul _ _

noncomputable instance instGSemiring (d₀ : ℕ) : DirectSum.GSemiring (degree 𝒜 d₀) :=
  { (inferInstance : DirectSum.GNonUnitalNonAssocSemiring (degree 𝒜 d₀)),
    (inferInstance : GradedMonoid.GMonoid (degree 𝒜 d₀)) with
    natCast := fun n ↦ n • one 𝒜 d₀
    natCast_zero := natCast_zero 𝒜 d₀
    natCast_succ := natCast_succ 𝒜 d₀ }

noncomputable instance instGRing (d₀ : ℕ) : DirectSum.GRing (degree 𝒜 d₀) :=
  { (inferInstance : DirectSum.GSemiring (degree 𝒜 d₀)) with
    intCast := fun z ↦ z • one 𝒜 d₀
    intCast_ofNat := intCast_ofNat 𝒜 d₀
    intCast_negSucc_ofNat := intCast_negSucc 𝒜 d₀ }

noncomputable instance instGCommSemiring (d₀ : ℕ) : DirectSum.GCommSemiring (degree 𝒜 d₀) :=
  { (inferInstance : DirectSum.GSemiring (degree 𝒜 d₀)),
    (inferInstance : GradedMonoid.GCommMonoid (degree 𝒜 d₀)) with }

noncomputable instance instGCommRing (d₀ : ℕ) : DirectSum.GCommRing (degree 𝒜 d₀) :=
  { (inferInstance : DirectSum.GRing (degree 𝒜 d₀)),
    (inferInstance : DirectSum.GCommSemiring (degree 𝒜 d₀)) with }

/-- The canonical inclusion of the lower-truncated direct sum in the original ring. -/
noncomputable def inclusionAddHom (d₀ : ℕ) : algebra 𝒜 d₀ →+ A :=
  DirectSum.toAddMonoid fun i ↦ AddSubgroupClass.subtype (𝒜 i.1)

theorem inclusionAddHom_one (d₀ : ℕ) : inclusionAddHom 𝒜 d₀ 1 = 1 := by
  change DirectSum.toAddMonoid _ (DirectSum.of _ 0 _) = _
  rw [DirectSum.toAddMonoid_of]
  rfl
theorem inclusionAddHom_mul (d₀ : ℕ) (x y : algebra 𝒜 d₀) :
    inclusionAddHom 𝒜 d₀ (x * y) = inclusionAddHom 𝒜 d₀ x * inclusionAddHom 𝒜 d₀ y := by
  exact (DirectSum.toSemiring
    (fun i : ActualTruncationIndex d₀ ↦ AddSubgroupClass.subtype (𝒜 i.1))
    (by rfl) (by intros; rfl)).map_mul x y

noncomputable def inclusion (d₀ : ℕ) : algebra 𝒜 d₀ →+* A where
  toFun := inclusionAddHom 𝒜 d₀
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := inclusionAddHom_one 𝒜 d₀
  map_mul' := inclusionAddHom_mul 𝒜 d₀

@[simp] theorem inclusion_of (d₀ : ℕ) (i : ActualTruncationIndex d₀) (x : degree 𝒜 d₀ i) :
    inclusion 𝒜 d₀ (DirectSum.of (degree 𝒜 d₀) i x) = (x : A) := by
  simp [inclusion, inclusionAddHom]

theorem index_two_mem : actualTruncationIndex 2 2 := Or.inr (le_refl _)
theorem index_three_mem : actualTruncationIndex 2 3 := Or.inr (by decide)


/-! ### The lower truncation with its original natural-number degrees

The retained-index presentation above omits empty summands.  Here every natural number is
an index, and the omitted summands are the actual zero subgroup.  Neither presentation
rescales the degrees, as a Veronese construction would.
-/

/-- The original degree-`n` subgroup: retain `𝒜 n` at zero and above the cutoff. -/
def originalPiece (d₀ n : ℕ) : AddSubgroup A := by
  classical
  exact if actualTruncationIndex d₀ n then AddSubgroup.ofClass (𝒜 n) else ⊥

omit [GradedRing 𝒜] in
@[simp] theorem originalPiece_retained (d₀ n : ℕ) (h : actualTruncationIndex d₀ n) :
    originalPiece 𝒜 d₀ n = AddSubgroup.ofClass (𝒜 n) := by
  classical
  simp [originalPiece, h]

omit [GradedRing 𝒜] in
@[simp] theorem originalPiece_discarded (d₀ n : ℕ) (h : ¬ actualTruncationIndex d₀ n) :
    originalPiece 𝒜 d₀ n = ⊥ := by
  classical
  simp [originalPiece, h]

omit [GradedRing 𝒜] in
theorem originalPiece_le (d₀ n : ℕ) :
    originalPiece 𝒜 d₀ n ≤ AddSubgroup.ofClass (𝒜 n) := by
  classical
  by_cases h : actualTruncationIndex d₀ n <;> simp [originalPiece, h]

abbrev originalDegree (d₀ n : ℕ) : Type u := originalPiece 𝒜 d₀ n

omit [GradedRing 𝒜] in
/-- The zero summands have no nonzero elements. -/
theorem originalDegree_eq_zero (d₀ n : ℕ) (h : ¬ actualTruncationIndex d₀ n)
    (x : originalDegree 𝒜 d₀ n) : x = 0 := by
  apply Subtype.ext
  exact AddSubgroup.mem_bot.mp ((originalPiece_discarded 𝒜 d₀ n h).le x.property)

theorem index_add_mem (d₀ i j : ℕ)
    (hi : actualTruncationIndex d₀ i) (hj : actualTruncationIndex d₀ j) :
    actualTruncationIndex d₀ (i + j) := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem originalPiece_one_mem (d₀ : ℕ) : (1 : A) ∈ originalPiece 𝒜 d₀ 0 := by
  rw [originalPiece_retained 𝒜 d₀ 0 (Or.inl rfl)]
  exact SetLike.one_mem_graded 𝒜

theorem originalPiece_mul_mem (d₀ : ℕ) {i j : ℕ} {x y : A}
    (hx : x ∈ originalPiece 𝒜 d₀ i) (hy : y ∈ originalPiece 𝒜 d₀ j) :
    x * y ∈ originalPiece 𝒜 d₀ (i + j) := by
  classical
  by_cases hi : actualTruncationIndex d₀ i
  · by_cases hj : actualTruncationIndex d₀ j
    · rw [originalPiece_retained 𝒜 d₀ (i + j) (index_add_mem d₀ i j hi hj)]
      exact SetLike.mul_mem_graded (originalPiece_le 𝒜 d₀ i hx)
        (originalPiece_le 𝒜 d₀ j hy)
    · rw [originalPiece_discarded 𝒜 d₀ j hj] at hy
      rw [AddSubgroup.mem_bot.mp hy, MulZeroClass.mul_zero]
      exact zero_mem _
  · rw [originalPiece_discarded 𝒜 d₀ i hi] at hx
    rw [AddSubgroup.mem_bot.mp hx, MulZeroClass.zero_mul]
    exact zero_mem _

/-- Multiplication and the unit are inherited from the source ring. -/
instance originalGradedMonoid (d₀ : ℕ) : SetLike.GradedMonoid (originalPiece 𝒜 d₀) where
  one_mem := originalPiece_one_mem 𝒜 d₀
  mul_mem := by
    intro i j x y hx hy
    exact originalPiece_mul_mem 𝒜 d₀ hx hy

/-- The lower-truncated ring indexed by the original degrees, including zero summands. -/
abbrev originalAlgebra (d₀ : ℕ) : Type u := ⨁ n : ℕ, originalDegree 𝒜 d₀ n

/-- The canonical graded commutative ring structure uses mathlib's subgroup construction. -/
noncomputable instance originalGCommRing (d₀ : ℕ) :
    DirectSum.GCommRing (originalDegree 𝒜 d₀) :=
  inferInstanceAs (DirectSum.GCommRing (fun n ↦ ↥(originalPiece 𝒜 d₀ n)))

abbrev originalOne (d₀ : ℕ) : originalDegree 𝒜 d₀ 0 := GradedMonoid.GOne.one

abbrev originalMul (d₀ i j : ℕ) :
    originalDegree 𝒜 d₀ i → originalDegree 𝒜 d₀ j → originalDegree 𝒜 d₀ (i + j) :=
  GradedMonoid.GMul.mul

@[simp] theorem originalOne_coe (d₀ : ℕ) : (originalOne 𝒜 d₀ : A) = 1 := rfl

@[simp] theorem originalMul_coe (d₀ i j : ℕ)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    (originalMul 𝒜 d₀ i j x y : A) = (x : A) * (y : A) := rfl

theorem original_one_mul (d₀ : ℕ) (x : GradedMonoid (originalDegree 𝒜 d₀)) :
    (1 : GradedMonoid (originalDegree 𝒜 d₀)) * x = x := _root_.one_mul x

theorem original_mul_one (d₀ : ℕ) (x : GradedMonoid (originalDegree 𝒜 d₀)) :
    x * (1 : GradedMonoid (originalDegree 𝒜 d₀)) = x := _root_.mul_one x

theorem original_mul_assoc (d₀ : ℕ) (x y z : GradedMonoid (originalDegree 𝒜 d₀)) :
    x * y * z = x * (y * z) := _root_.mul_assoc x y z

@[simp] theorem originalMul_discarded_left (d₀ i j : ℕ)
    (hi : ¬ actualTruncationIndex d₀ i)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    originalMul 𝒜 d₀ i j x y = 0 := by
  rw [originalDegree_eq_zero 𝒜 d₀ i hi x]
  exact DirectSum.GNonUnitalNonAssocSemiring.zero_mul y

@[simp] theorem originalMul_discarded_right (d₀ i j : ℕ)
    (hj : ¬ actualTruncationIndex d₀ j)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    originalMul 𝒜 d₀ i j x y = 0 := by
  rw [originalDegree_eq_zero 𝒜 d₀ j hj y]
  exact DirectSum.GNonUnitalNonAssocSemiring.mul_zero x

/-- If the output degree is discarded, the homogeneous product is explicitly zero. -/
@[simp] theorem originalMul_discarded_degree (d₀ i j : ℕ)
    (h : ¬ actualTruncationIndex d₀ (i + j))
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    originalMul 𝒜 d₀ i j x y = 0 :=
  originalDegree_eq_zero 𝒜 d₀ (i + j) h _

/-- The direct-sum unit lies in the original degree zero. -/
theorem originalAlgebra_one (d₀ : ℕ) :
    (1 : originalAlgebra 𝒜 d₀) =
      DirectSum.of (originalDegree 𝒜 d₀) 0 (originalOne 𝒜 d₀) := rfl

/-- The direct-sum multiplication adds the original degree labels. -/
theorem originalAlgebra_of_mul_of (d₀ i j : ℕ)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    DirectSum.of (originalDegree 𝒜 d₀) i x * DirectSum.of (originalDegree 𝒜 d₀) j y =
      DirectSum.of (originalDegree 𝒜 d₀) (i + j) (originalMul 𝒜 d₀ i j x y) :=
  DirectSum.of_mul_of x y

/-- Insert a retained homogeneous element without changing its natural degree. -/
def originalOfRetained (d₀ n : ℕ) (h : actualTruncationIndex d₀ n) :
    𝒜 n →+ originalDegree 𝒜 d₀ n where
  toFun x := ⟨x, by rw [originalPiece_retained 𝒜 d₀ n h]; exact x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [GradedRing 𝒜] in
@[simp] theorem originalOfRetained_coe (d₀ n : ℕ) (h : actualTruncationIndex d₀ n)
    (x : 𝒜 n) : (originalOfRetained 𝒜 d₀ n h x : A) = (x : A) := rfl

/-- The component of the comparison to the retained-index presentation. -/
noncomputable def toRetainedComponent (d₀ n : ℕ) :
    originalDegree 𝒜 d₀ n →+ algebra 𝒜 d₀ := by
  classical
  exact if h : actualTruncationIndex d₀ n then
    (DirectSum.of (degree 𝒜 d₀) ⟨n, h⟩).comp
      { toFun := fun x ↦ ⟨x, originalPiece_le 𝒜 d₀ n x.property⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
  else 0

@[simp] theorem toRetainedComponent_retained (d₀ n : ℕ)
    (h : actualTruncationIndex d₀ n) (x : originalDegree 𝒜 d₀ n) :
    toRetainedComponent 𝒜 d₀ n x =
      DirectSum.of (degree 𝒜 d₀) ⟨n, h⟩
        ⟨x, originalPiece_le 𝒜 d₀ n x.property⟩ := by
  classical
  simp [toRetainedComponent, h]

@[simp] theorem toRetainedComponent_discarded (d₀ n : ℕ)
    (h : ¬ actualTruncationIndex d₀ n) (x : originalDegree 𝒜 d₀ n) :
    toRetainedComponent 𝒜 d₀ n x = 0 := by
  classical
  simp [toRetainedComponent, h]

theorem toRetainedComponent_one (d₀ : ℕ) :
    toRetainedComponent 𝒜 d₀ 0 (originalOne 𝒜 d₀) = 1 := by
  rw [toRetainedComponent_retained 𝒜 d₀ 0 (Or.inl rfl)]
  rfl

theorem toRetainedComponent_mul (d₀ i j : ℕ)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    toRetainedComponent 𝒜 d₀ (i + j) (originalMul 𝒜 d₀ i j x y) =
      toRetainedComponent 𝒜 d₀ i x * toRetainedComponent 𝒜 d₀ j y := by
  classical
  by_cases hi : actualTruncationIndex d₀ i
  · by_cases hj : actualTruncationIndex d₀ j
    · rw [toRetainedComponent_retained 𝒜 d₀ i hi,
        toRetainedComponent_retained 𝒜 d₀ j hj,
        toRetainedComponent_retained 𝒜 d₀ (i + j) (index_add_mem d₀ i j hi hj),
        DirectSum.of_mul_of]
      rfl
    · rw [originalDegree_eq_zero 𝒜 d₀ j hj y]
      simp [originalMul, DirectSum.GNonUnitalNonAssocSemiring.mul_zero]
  · rw [originalDegree_eq_zero 𝒜 d₀ i hi x]
    simp [originalMul, DirectSum.GNonUnitalNonAssocSemiring.zero_mul]

/-- The explicit ring comparison, assembled from the actual homogeneous inclusions. -/
noncomputable def toRetained (d₀ : ℕ) : originalAlgebra 𝒜 d₀ →+* algebra 𝒜 d₀ :=
  DirectSum.toSemiring (toRetainedComponent 𝒜 d₀) (toRetainedComponent_one 𝒜 d₀)
    (fun {i j} x y ↦ toRetainedComponent_mul 𝒜 d₀ i j x y)

@[simp] theorem toRetained_of (d₀ n : ℕ) (x : originalDegree 𝒜 d₀ n) :
    toRetained 𝒜 d₀ (DirectSum.of (originalDegree 𝒜 d₀) n x) =
      toRetainedComponent 𝒜 d₀ n x := DirectSum.toSemiring_of _ _ _ _ _

@[simp] theorem toRetained_of_discarded (d₀ n : ℕ)
    (h : ¬ actualTruncationIndex d₀ n) (x : originalDegree 𝒜 d₀ n) :
    toRetained 𝒜 d₀ (DirectSum.of (originalDegree 𝒜 d₀) n x) = 0 := by
  rw [toRetained_of, toRetainedComponent_discarded 𝒜 d₀ n h]

theorem toRetained_map_one (d₀ : ℕ) : toRetained 𝒜 d₀ 1 = 1 := map_one _

theorem toRetained_map_mul (d₀ : ℕ) (x y : originalAlgebra 𝒜 d₀) :
    toRetained 𝒜 d₀ (x * y) = toRetained 𝒜 d₀ x * toRetained 𝒜 d₀ y := map_mul _ _ _

/-- The reverse comparison inserts each retained summand at its original degree. -/
noncomputable def fromRetained (d₀ : ℕ) : algebra 𝒜 d₀ →+* originalAlgebra 𝒜 d₀ :=
  DirectSum.toSemiring
    (fun i ↦ (DirectSum.of (originalDegree 𝒜 d₀) i.1).comp
      (originalOfRetained 𝒜 d₀ i.1 i.2))
    (by rfl)
    (by
      intro i j x y
      change DirectSum.of (originalDegree 𝒜 d₀) (i.1 + j.1) _ =
        DirectSum.of (originalDegree 𝒜 d₀) i.1 _ *
          DirectSum.of (originalDegree 𝒜 d₀) j.1 _
      rw [DirectSum.of_mul_of]
      rfl)

@[simp] theorem fromRetained_of (d₀ : ℕ) (i : ActualTruncationIndex d₀)
    (x : degree 𝒜 d₀ i) :
    fromRetained 𝒜 d₀ (DirectSum.of (degree 𝒜 d₀) i x) =
      DirectSum.of (originalDegree 𝒜 d₀) i.1 (originalOfRetained 𝒜 d₀ i.1 i.2 x) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem toRetained_fromRetained (d₀ : ℕ) :
    (toRetained 𝒜 d₀).comp (fromRetained 𝒜 d₀) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro i x
  change toRetained 𝒜 d₀ (fromRetained 𝒜 d₀ (DirectSum.of (degree 𝒜 d₀) i x)) =
    DirectSum.of (degree 𝒜 d₀) i x
  rw [fromRetained_of, toRetained_of, toRetainedComponent_retained 𝒜 d₀ i.1 i.2]
  rfl

theorem fromRetained_toRetained (d₀ : ℕ) :
    (fromRetained 𝒜 d₀).comp (toRetained 𝒜 d₀) = RingHom.id _ := by
  apply DirectSum.ringHom_ext
  intro n x
  change fromRetained 𝒜 d₀ (toRetained 𝒜 d₀
    (DirectSum.of (originalDegree 𝒜 d₀) n x)) = DirectSum.of (originalDegree 𝒜 d₀) n x
  classical
  by_cases h : actualTruncationIndex d₀ n
  · rw [toRetained_of, toRetainedComponent_retained 𝒜 d₀ n h, fromRetained_of]
    rfl
  · rw [originalDegree_eq_zero 𝒜 d₀ n h x]
    simp

/-- An explicit ring equivalence between the two presentations of the lower truncation. -/
noncomputable def retainedRingEquiv (d₀ : ℕ) : originalAlgebra 𝒜 d₀ ≃+* algebra 𝒜 d₀ :=
  { toRetained 𝒜 d₀ with
    invFun := fromRetained 𝒜 d₀
    left_inv := fun x ↦ DFunLike.congr_fun (fromRetained_toRetained 𝒜 d₀) x
    right_inv := fun x ↦ DFunLike.congr_fun (toRetained_fromRetained 𝒜 d₀) x }

/-- The inclusion of the original-degree presentation into the source ring. -/
noncomputable def originalInclusion (d₀ : ℕ) : originalAlgebra 𝒜 d₀ →+* A :=
  DirectSum.coeRingHom (originalPiece 𝒜 d₀)

@[simp] theorem originalInclusion_of (d₀ n : ℕ) (x : originalDegree 𝒜 d₀ n) :
    originalInclusion 𝒜 d₀ (DirectSum.of (originalDegree 𝒜 d₀) n x) = (x : A) :=
  DirectSum.coeRingHom_of _ _ _

theorem originalInclusion_of_mul_of (d₀ i j : ℕ)
    (x : originalDegree 𝒜 d₀ i) (y : originalDegree 𝒜 d₀ j) :
    originalInclusion 𝒜 d₀
      (DirectSum.of (originalDegree 𝒜 d₀) i x *
        DirectSum.of (originalDegree 𝒜 d₀) j y) = (x : A) * (y : A) := by
  rw [originalAlgebra_of_mul_of, originalInclusion_of, originalMul_coe]

@[simp] theorem originalInclusion_of_discarded (d₀ n : ℕ)
    (h : ¬ actualTruncationIndex d₀ n) (x : originalDegree 𝒜 d₀ n) :
    originalInclusion 𝒜 d₀ (DirectSum.of (originalDegree 𝒜 d₀) n x) = 0 := by
  rw [originalDegree_eq_zero 𝒜 d₀ n h x]
  simp

theorem inclusion_toRetained (d₀ : ℕ) :
    (inclusion 𝒜 d₀).comp (toRetained 𝒜 d₀) = originalInclusion 𝒜 d₀ := by
  apply DirectSum.ringHom_ext
  intro n x
  classical
  by_cases h : actualTruncationIndex d₀ n
  · simp [h]
  · rw [originalDegree_eq_zero 𝒜 d₀ n h x]
    simp

@[simp] theorem originalInclusion_map_one (d₀ : ℕ) : originalInclusion 𝒜 d₀ 1 = 1 :=
  map_one _

theorem originalInclusion_map_mul (d₀ : ℕ) (x y : originalAlgebra 𝒜 d₀) :
    originalInclusion 𝒜 d₀ (x * y) =
      originalInclusion 𝒜 d₀ x * originalInclusion 𝒜 d₀ y := map_mul _ _ _

/-- At cutoff two the cubic component is retained at degree three, with its original value. -/
@[simp] theorem toRetained_degree_three (x : 𝒜 3) :
    toRetained 𝒜 2 (DirectSum.of (originalDegree 𝒜 2) 3
      (originalOfRetained 𝒜 2 3 index_three_mem x)) =
      DirectSum.of (degree 𝒜 2) ⟨3, index_three_mem⟩ x := by
  rw [toRetained_of, toRetainedComponent_retained 𝒜 2 3 index_three_mem]
  rfl

@[simp] theorem originalInclusion_degree_three (x : 𝒜 3) :
    originalInclusion 𝒜 2 (DirectSum.of (originalDegree 𝒜 2) 3
      (originalOfRetained 𝒜 2 3 index_three_mem x)) = (x : A) := by
  rw [originalInclusion_of]
  rfl

end ActualTruncation

/-! ### The original-degree presentation

`ActualTruncation.algebra` is indexed by the retained subtype.  The following small facade keeps
the original natural-number labels.  A positive degree below the cutoff is represented by the
bottom additive subgroup, hence its component is definitionally a zero component.  This is useful
to constructions which receive homogeneous pieces indexed by the original grading.
-/

def actualTruncationComponentSubgroup (d₀ n : ℕ) : AddSubgroup A where
  carrier := 𝒜 n
  zero_mem' := (0 : 𝒜 n).property
  add_mem' := by
    intro x y hx hy
    exact (⟨x, hx⟩ + ⟨y, hy⟩ : 𝒜 n).property
  neg_mem' := by
    intro x hx
    exact (-⟨x, hx⟩ : 𝒜 n).property

noncomputable def actualTruncationComponent (d₀ n : ℕ) : AddSubgroup A := by
  classical
  exact if h : actualTruncationIndex d₀ n then
    actualTruncationComponentSubgroup 𝒜 d₀ n else ⊥

abbrev actualTruncationDegree (d₀ n : ℕ) : Type u := actualTruncationComponent 𝒜 d₀ n

@[simp] theorem actualTruncationComponent_zero (d₀ n : ℕ)
    (h : ¬ actualTruncationIndex d₀ n) : actualTruncationComponent 𝒜 d₀ n = ⊥ := by
  simp [actualTruncationComponent, h]

theorem actualTruncationDegree_mem (d₀ n : ℕ) (x : actualTruncationDegree 𝒜 d₀ n) :
    (x : A) ∈ 𝒜 n := by
  classical
  by_cases h : actualTruncationIndex d₀ n
  · simpa [actualTruncationDegree, actualTruncationComponent, h,
      actualTruncationComponentSubgroup] using x.property
  · have hx : (x : A) = 0 := by simpa [actualTruncationDegree, actualTruncationComponent, h] using x.property
    simpa [hx] using (0 : 𝒜 n).property

theorem actualTruncationDegree_eq_zero (d₀ n : ℕ)
    (h : ¬ actualTruncationIndex d₀ n) (x : actualTruncationDegree 𝒜 d₀ n) :
    (x : A) = 0 := by
  classical
  simpa [actualTruncationDegree, actualTruncationComponent, h] using x.property

noncomputable def actualTruncationComponentToRetained
    (d₀ n : ℕ) : actualTruncationDegree 𝒜 d₀ n →+
      ActualTruncation.algebra 𝒜 d₀ :=
  by
    classical
    exact if h : actualTruncationIndex d₀ n then
    { toFun := fun x => DirectSum.of (ActualTruncation.degree 𝒜 d₀)
        ⟨n, h⟩ ⟨(x : A), by
          simpa [actualTruncationDegree, actualTruncationComponent, h,
            actualTruncationComponentSubgroup] using x.property⟩
      map_zero' := by
        exact (DirectSum.of (ActualTruncation.degree 𝒜 d₀) ⟨n, h⟩).map_zero
      map_add' := by
        intro x y
        let x' : ActualTruncation.degree 𝒜 d₀ ⟨n, h⟩ := ⟨(x : A), by
          simpa [actualTruncationDegree, actualTruncationComponent, h,
            actualTruncationComponentSubgroup] using x.property⟩
        let y' : ActualTruncation.degree 𝒜 d₀ ⟨n, h⟩ := ⟨(y : A), by
          simpa [actualTruncationDegree, actualTruncationComponent, h,
            actualTruncationComponentSubgroup] using y.property⟩
        exact (DirectSum.of (ActualTruncation.degree 𝒜 d₀) ⟨n, h⟩).map_add
          x' y' }
      else
      { toFun := fun _ => 0
        map_zero' := by rfl
        map_add' := by intro x y; simp }

@[simp] theorem actualTruncationComponentToRetained_apply
    (d₀ n : ℕ) (h : actualTruncationIndex d₀ n)
    (x : actualTruncationDegree 𝒜 d₀ n) :
    actualTruncationComponentToRetained 𝒜 d₀ n x =
      DirectSum.of (ActualTruncation.degree 𝒜 d₀) ⟨n, h⟩
        ⟨(x : A), by
          simpa [actualTruncationDegree, actualTruncationComponent, h,
            actualTruncationComponentSubgroup] using x.property⟩ := by
  classical
  simp [actualTruncationComponentToRetained, h]

@[simp] theorem actualTruncationComponentToRetained_apply_zero
    (d₀ n : ℕ) (h : ¬ actualTruncationIndex d₀ n)
    (x : actualTruncationDegree 𝒜 d₀ n) :
    actualTruncationComponentToRetained 𝒜 d₀ n x = 0 := by
  classical
  simp [actualTruncationComponentToRetained, h]

noncomputable def actualTruncationOriginalToRetained (d₀ : ℕ) :
    (⨁ n : ℕ, actualTruncationDegree 𝒜 d₀ n) →+
      ActualTruncation.algebra 𝒜 d₀ :=
  DirectSum.toAddMonoid (fun n ↦ actualTruncationComponentToRetained 𝒜 d₀ n)

@[simp] theorem actualTruncationOriginalToRetained_of
    (d₀ n : ℕ) (x : actualTruncationDegree 𝒜 d₀ n) :
    actualTruncationOriginalToRetained 𝒜 d₀ (DirectSum.of _ n x) =
      actualTruncationComponentToRetained 𝒜 d₀ n x := by
  simp [actualTruncationOriginalToRetained]

theorem actualTruncationOriginalToRetained_of_retained
    (d₀ n : ℕ) (h : actualTruncationIndex d₀ n)
    (x : actualTruncationDegree 𝒜 d₀ n) :
    actualTruncationOriginalToRetained 𝒜 d₀ (DirectSum.of _ n x) =
      DirectSum.of (ActualTruncation.degree 𝒜 d₀) ⟨n, h⟩
        ⟨(x : A), by
          simpa [actualTruncationDegree, actualTruncationComponent, h,
            actualTruncationComponentSubgroup] using x.property⟩ := by
  rw [actualTruncationOriginalToRetained_of]
  exact actualTruncationComponentToRetained_apply 𝒜 d₀ n h x

theorem actualTruncationOriginalToRetained_of_zero
    (d₀ n : ℕ) (h : ¬ actualTruncationIndex d₀ n)
    (x : actualTruncationDegree 𝒜 d₀ n) :
    actualTruncationOriginalToRetained 𝒜 d₀ (DirectSum.of _ n x) = 0 := by
  rw [actualTruncationOriginalToRetained_of]
  exact actualTruncationComponentToRetained_apply_zero 𝒜 d₀ n h x

theorem actualTruncation_cutoff_two_three :
    actualTruncationIndex 2 3 := ActualTruncation.index_three_mem

/-! The same zero-component convention for integer labels.  Negative labels are bottom pieces;
nonnegative labels use the original natural degree (with no reindexing). -/

noncomputable def actualTruncationIntComponent (d₀ : ℕ) (n : ℤ) : AddSubgroup A := by
  classical
  exact if h : n < 0 then ⊥ else actualTruncationComponent 𝒜 d₀ n.toNat

abbrev actualTruncationIntDegree (d₀ : ℕ) (n : ℤ) : Type u :=
  actualTruncationIntComponent 𝒜 d₀ n

theorem actualTruncationIntDegree_eq_zero (d₀ : ℕ) {n : ℤ} (hn : n < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ n) : (x : A) = 0 := by
  classical
  simpa [actualTruncationIntDegree, actualTruncationIntComponent, hn] using x.property

theorem actualTruncationIntComponent_nonneg (d₀ : ℕ) {n : ℤ} (hn : 0 ≤ n) :
    actualTruncationIntComponent 𝒜 d₀ n = actualTruncationComponent 𝒜 d₀ n.toNat := by
  classical
  simp [actualTruncationIntComponent, not_lt.mpr hn]

/-- A negative integer degree is the explicit zero subgroup, including at cutoff zero. -/
@[simp] theorem actualTruncationIntComponent_neg (d₀ : ℕ) {n : ℤ} (hn : n < 0) :
    actualTruncationIntComponent 𝒜 d₀ n = ⊥ := by
  classical
  simp [actualTruncationIntComponent, hn]

/-- Nonnegative integer labels retain exactly the original natural-number component. -/
@[simp] theorem actualTruncationIntComponent_nat (d₀ n : ℕ) :
    actualTruncationIntComponent 𝒜 d₀ (n : ℤ) = ActualTruncation.originalPiece 𝒜 d₀ n := by
  classical
  rw [actualTruncationIntComponent_nonneg 𝒜 d₀ (Int.natCast_nonneg n)]
  simp only [Int.toNat_natCast]
  by_cases h : actualTruncationIndex d₀ n
  · simp only [actualTruncationComponent, dif_pos h,
      ActualTruncation.originalPiece_retained 𝒜 d₀ n h]
    rfl
  · simp [actualTruncationComponent, h]

/-- An explicit comparison of homogeneous pieces which does not change the degree. -/
noncomputable def actualTruncationIntOfNat (d₀ n : ℕ) :
    ActualTruncation.originalDegree 𝒜 d₀ n ≃+ actualTruncationIntDegree 𝒜 d₀ (n : ℤ) where
  toFun x := ⟨x, (actualTruncationIntComponent_nat 𝒜 d₀ n).symm.le x.property⟩
  invFun x := ⟨x, (actualTruncationIntComponent_nat 𝒜 d₀ n).le x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem actualTruncationIntOfNat_coe (d₀ n : ℕ)
    (x : ActualTruncation.originalDegree 𝒜 d₀ n) :
    (actualTruncationIntOfNat 𝒜 d₀ n x : A) = (x : A) := rfl

theorem actualTruncationInt_one_mem (d₀ : ℕ) :
    (1 : A) ∈ actualTruncationIntComponent 𝒜 d₀ 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, actualTruncationIntComponent_nat]
  exact ActualTruncation.originalPiece_one_mem 𝒜 d₀

theorem actualTruncationInt_mul_mem (d₀ : ℕ) {i j : ℤ} {x y : A}
    (hx : x ∈ actualTruncationIntComponent 𝒜 d₀ i)
    (hy : y ∈ actualTruncationIntComponent 𝒜 d₀ j) :
    x * y ∈ actualTruncationIntComponent 𝒜 d₀ (i + j) := by
  by_cases hi : i < 0
  · rw [actualTruncationIntComponent_neg 𝒜 d₀ hi] at hx
    rw [AddSubgroup.mem_bot.mp hx, MulZeroClass.zero_mul]
    exact zero_mem _
  by_cases hj : j < 0
  · rw [actualTruncationIntComponent_neg 𝒜 d₀ hj] at hy
    rw [AddSubgroup.mem_bot.mp hy, MulZeroClass.mul_zero]
    exact zero_mem _
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  rw [actualTruncationIntComponent_nat] at hx hy
  rw [← Int.natCast_add, actualTruncationIntComponent_nat]
  exact ActualTruncation.originalPiece_mul_mem 𝒜 d₀ hx hy

/-- The integer grading inherits its multiplication and unit from the source ring. -/
noncomputable instance actualTruncationIntGradedMonoid (d₀ : ℕ) :
    SetLike.GradedMonoid (actualTruncationIntComponent 𝒜 d₀) where
  one_mem := actualTruncationInt_one_mem 𝒜 d₀
  mul_mem := by
    intro i j x y hx hy
    exact actualTruncationInt_mul_mem 𝒜 d₀ hx hy

abbrev actualTruncationIntAlgebra (d₀ : ℕ) : Type u :=
  ⨁ n : ℤ, actualTruncationIntDegree 𝒜 d₀ n

noncomputable instance actualTruncationIntGCommRing (d₀ : ℕ) :
    DirectSum.GCommRing (actualTruncationIntDegree 𝒜 d₀) :=
  inferInstanceAs (DirectSum.GCommRing (fun n ↦ ↥(actualTruncationIntComponent 𝒜 d₀ n)))

abbrev actualTruncationIntOne (d₀ : ℕ) : actualTruncationIntDegree 𝒜 d₀ 0 :=
  GradedMonoid.GOne.one

abbrev actualTruncationIntMul (d₀ : ℕ) (i j : ℤ) :
    actualTruncationIntDegree 𝒜 d₀ i → actualTruncationIntDegree 𝒜 d₀ j →
      actualTruncationIntDegree 𝒜 d₀ (i + j) := GradedMonoid.GMul.mul

@[simp] theorem actualTruncationIntOne_coe (d₀ : ℕ) :
    (actualTruncationIntOne 𝒜 d₀ : A) = 1 := rfl

@[simp] theorem actualTruncationIntMul_coe (d₀ : ℕ) (i j : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    (actualTruncationIntMul 𝒜 d₀ i j x y : A) = (x : A) * (y : A) := rfl

/-- The homogeneous unit agrees with the original natural degree-zero unit. -/
@[simp] theorem actualTruncationIntOfNat_one (d₀ : ℕ) :
    actualTruncationIntOfNat 𝒜 d₀ 0 (ActualTruncation.originalOne 𝒜 d₀) =
      actualTruncationIntOne 𝒜 d₀ := Subtype.ext rfl

/-- Products of nonnegative pieces use the original sum of natural degrees. -/
theorem actualTruncationIntMul_ofNat (d₀ i j : ℕ)
    (x : ActualTruncation.originalDegree 𝒜 d₀ i)
    (y : ActualTruncation.originalDegree 𝒜 d₀ j) :
    GradedMonoid.mk ((i : ℤ) + (j : ℤ))
        (actualTruncationIntMul 𝒜 d₀ i j
          (actualTruncationIntOfNat 𝒜 d₀ i x) (actualTruncationIntOfNat 𝒜 d₀ j y)) =
      GradedMonoid.mk ((i + j : ℕ) : ℤ)
        (actualTruncationIntOfNat 𝒜 d₀ (i + j) (ActualTruncation.originalMul 𝒜 d₀ i j x y)) :=
  Sigma.subtype_ext (by
    change (i : ℤ) + (j : ℤ) = ((i + j : ℕ) : ℤ)
    omega) rfl

theorem actualTruncationIntDegree_zero (d₀ : ℕ) {n : ℤ} (hn : n < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ n) : x = 0 := by
  apply Subtype.ext
  exact actualTruncationIntDegree_eq_zero 𝒜 d₀ hn x

@[simp] theorem actualTruncationIntMul_neg_left (d₀ : ℕ) {i j : ℤ} (hi : i < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    actualTruncationIntMul 𝒜 d₀ i j x y = 0 := by
  apply Subtype.ext
  simp only [actualTruncationIntMul_coe, actualTruncationIntDegree_eq_zero 𝒜 d₀ hi x,
    MulZeroClass.zero_mul, ZeroMemClass.coe_zero]

@[simp] theorem actualTruncationIntMul_neg_right (d₀ : ℕ) {i j : ℤ} (hj : j < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    actualTruncationIntMul 𝒜 d₀ i j x y = 0 := by
  apply Subtype.ext
  simp only [actualTruncationIntMul_coe, actualTruncationIntDegree_eq_zero 𝒜 d₀ hj y,
    MulZeroClass.mul_zero, ZeroMemClass.coe_zero]

@[simp] theorem actualTruncationIntMul_neg_degree (d₀ : ℕ) {i j : ℤ} (h : i + j < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    actualTruncationIntMul 𝒜 d₀ i j x y = 0 := actualTruncationIntDegree_zero 𝒜 d₀ h _

theorem actualTruncationIntAlgebra_one (d₀ : ℕ) :
    (1 : actualTruncationIntAlgebra 𝒜 d₀) =
      DirectSum.of (actualTruncationIntDegree 𝒜 d₀) 0 (actualTruncationIntOne 𝒜 d₀) := rfl

theorem actualTruncationIntAlgebra_of_mul_of (d₀ : ℕ) (i j : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    DirectSum.of (actualTruncationIntDegree 𝒜 d₀) i x *
      DirectSum.of (actualTruncationIntDegree 𝒜 d₀) j y =
        DirectSum.of (actualTruncationIntDegree 𝒜 d₀) (i + j)
          (actualTruncationIntMul 𝒜 d₀ i j x y) := DirectSum.of_mul_of x y

theorem actualTruncationInt_one_mul (d₀ : ℕ)
    (x : GradedMonoid (actualTruncationIntDegree 𝒜 d₀)) : 1 * x = x := _root_.one_mul x

theorem actualTruncationInt_mul_one (d₀ : ℕ)
    (x : GradedMonoid (actualTruncationIntDegree 𝒜 d₀)) : x * 1 = x := _root_.mul_one x

theorem actualTruncationInt_mul_assoc (d₀ : ℕ)
    (x y z : GradedMonoid (actualTruncationIntDegree 𝒜 d₀)) :
    x * y * z = x * (y * z) := _root_.mul_assoc x y z

/-- Recompose the actual integer homogeneous pieces in the original algebra. -/
noncomputable def actualTruncationIntInclusion (d₀ : ℕ) :
    actualTruncationIntAlgebra 𝒜 d₀ →+* A :=
  DirectSum.coeRingHom (actualTruncationIntComponent 𝒜 d₀)

@[simp] theorem actualTruncationIntInclusion_of (d₀ : ℕ) (n : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ n) :
    actualTruncationIntInclusion 𝒜 d₀ (DirectSum.of (actualTruncationIntDegree 𝒜 d₀) n x) =
      (x : A) := DirectSum.coeRingHom_of _ _ _

section Restriction

variable {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable (ℬ : ℕ → τ) [GradedRing ℬ] (ρ : 𝒜 →+*ᵍ ℬ)

/-- A graded restriction preserves the actual integer component, including zero components. -/
theorem actualTruncationIntRestriction_mem (d₀ : ℕ) (n : ℤ) {x : A}
    (hx : x ∈ actualTruncationIntComponent 𝒜 d₀ n) :
    ρ x ∈ actualTruncationIntComponent ℬ d₀ n := by
  cases n with
  | ofNat n =>
    change x ∈ actualTruncationIntComponent 𝒜 d₀ (n : ℤ) at hx
    change ρ x ∈ actualTruncationIntComponent ℬ d₀ (n : ℤ)
    rw [actualTruncationIntComponent_nat] at hx ⊢
    by_cases h : actualTruncationIndex d₀ n
    · rw [ActualTruncation.originalPiece_retained ℬ d₀ n h]
      exact ρ.map_mem (ActualTruncation.originalPiece_le 𝒜 d₀ n hx)
    · rw [ActualTruncation.originalPiece_discarded 𝒜 d₀ n h] at hx
      rw [AddSubgroup.mem_bot.mp hx, map_zero]
      exact zero_mem _
  | negSucc n =>
    rw [actualTruncationIntComponent_neg 𝒜 d₀ (by omega)] at hx
    rw [AddSubgroup.mem_bot.mp hx, map_zero]
    exact zero_mem _

/-- Degreewise restriction along the specified graded ring map. -/
noncomputable def actualTruncationIntRestriction (d₀ : ℕ) (n : ℤ) :
    actualTruncationIntDegree 𝒜 d₀ n →+ actualTruncationIntDegree ℬ d₀ n where
  toFun x := ⟨ρ x, actualTruncationIntRestriction_mem 𝒜 ℬ ρ d₀ n x.property⟩
  map_zero' := Subtype.ext (map_zero ρ)
  map_add' x y := Subtype.ext (map_add ρ (x : A) (y : A))

@[simp] theorem actualTruncationIntRestriction_coe (d₀ : ℕ) (n : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ n) :
    (actualTruncationIntRestriction 𝒜 ℬ ρ d₀ n x : B) = ρ (x : A) := rfl

@[simp] theorem actualTruncationIntRestriction_one (d₀ : ℕ) :
    actualTruncationIntRestriction 𝒜 ℬ ρ d₀ 0 (actualTruncationIntOne 𝒜 d₀) =
      actualTruncationIntOne ℬ d₀ := Subtype.ext (map_one ρ)

theorem actualTruncationIntRestriction_mul (d₀ : ℕ) (i j : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ i) (y : actualTruncationIntDegree 𝒜 d₀ j) :
    actualTruncationIntRestriction 𝒜 ℬ ρ d₀ (i + j) (actualTruncationIntMul 𝒜 d₀ i j x y) =
      actualTruncationIntMul ℬ d₀ i j (actualTruncationIntRestriction 𝒜 ℬ ρ d₀ i x)
        (actualTruncationIntRestriction 𝒜 ℬ ρ d₀ j y) := Subtype.ext (map_mul ρ (x : A) (y : A))

@[simp] theorem actualTruncationIntRestriction_neg (d₀ : ℕ) {n : ℤ} (hn : n < 0)
    (x : actualTruncationIntDegree 𝒜 d₀ n) :
    actualTruncationIntRestriction 𝒜 ℬ ρ d₀ n x = 0 := by
  rw [actualTruncationIntDegree_zero 𝒜 d₀ hn x, map_zero]

/-- The restriction of section algebras, assembled from the specified homogeneous maps. -/
noncomputable def actualTruncationIntRestrictionRingHom (d₀ : ℕ) :
    actualTruncationIntAlgebra 𝒜 d₀ →+* actualTruncationIntAlgebra ℬ d₀ :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (actualTruncationIntDegree ℬ d₀) n).comp
      (actualTruncationIntRestriction 𝒜 ℬ ρ d₀ n))
    (by rw [AddMonoidHom.comp_apply, actualTruncationIntRestriction_one]; rfl)
    (by
      intro i j x y
      simp only [AddMonoidHom.comp_apply, actualTruncationIntRestriction_mul,
        DirectSum.of_mul_of])

@[simp] theorem actualTruncationIntRestrictionRingHom_of (d₀ : ℕ) (n : ℤ)
    (x : actualTruncationIntDegree 𝒜 d₀ n) :
    actualTruncationIntRestrictionRingHom 𝒜 ℬ ρ d₀
        (DirectSum.of (actualTruncationIntDegree 𝒜 d₀) n x) =
      DirectSum.of (actualTruncationIntDegree ℬ d₀) n
        (actualTruncationIntRestriction 𝒜 ℬ ρ d₀ n x) := DirectSum.toSemiring_of _ _ _ _ _

end Restriction

section Scalars

variable {R : Type u} [CommRing R] (φ : R →+* A) (hφ : ∀ r, φ r ∈ 𝒜 0)

/-- The degree-zero interface uses the prescribed scalar map and its actual image in `𝒜 0`.
It does not identify the degree-zero algebra with the coefficient ring. -/
noncomputable def actualTruncationIntScalar (d₀ : ℕ) (r : R) :
    actualTruncationIntDegree 𝒜 d₀ 0 :=
  ⟨φ r, by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, actualTruncationIntComponent_nat,
      ActualTruncation.originalPiece_retained 𝒜 d₀ 0 (Or.inl rfl)]
    exact hφ r⟩

@[simp] theorem actualTruncationIntScalar_coe (d₀ : ℕ) (r : R) :
    (actualTruncationIntScalar 𝒜 φ hφ d₀ r : A) = φ r := rfl

@[simp] theorem actualTruncationIntScalar_one (d₀ : ℕ) :
    actualTruncationIntScalar 𝒜 φ hφ d₀ 1 = actualTruncationIntOne 𝒜 d₀ :=
  Subtype.ext (map_one φ)

theorem actualTruncationIntScalar_mul (d₀ : ℕ) (r s : R) :
    actualTruncationIntScalar 𝒜 φ hφ d₀ (r * s) =
      actualTruncationIntMul 𝒜 d₀ 0 0 (actualTruncationIntScalar 𝒜 φ hφ d₀ r)
        (actualTruncationIntScalar 𝒜 φ hφ d₀ s) := Subtype.ext (map_mul φ r s)

/-- The specified coefficient map into the truncated section algebra, concentrated in degree zero. -/
noncomputable def actualTruncationIntScalarMap (d₀ : ℕ) :
    R →+* actualTruncationIntAlgebra 𝒜 d₀ where
  toFun r := DirectSum.of (actualTruncationIntDegree 𝒜 d₀) 0
    (actualTruncationIntScalar 𝒜 φ hφ d₀ r)
  map_zero' := by
    have h : actualTruncationIntScalar 𝒜 φ hφ d₀ 0 = 0 := Subtype.ext (map_zero φ)
    rw [h, map_zero]
  map_add' r s := by
    have h : actualTruncationIntScalar 𝒜 φ hφ d₀ (r + s) =
        actualTruncationIntScalar 𝒜 φ hφ d₀ r + actualTruncationIntScalar 𝒜 φ hφ d₀ s :=
      Subtype.ext (map_add φ r s)
    rw [h, map_add]
  map_one' := by rw [actualTruncationIntScalar_one]; rfl
  map_mul' r s := by rw [actualTruncationIntScalar_mul, DirectSum.of_mul_of]; rfl

@[simp] theorem actualTruncationIntInclusion_scalar (d₀ : ℕ) (r : R) :
    actualTruncationIntInclusion 𝒜 d₀ (actualTruncationIntScalarMap 𝒜 φ hφ d₀ r) = φ r :=
  actualTruncationIntInclusion_of 𝒜 d₀ 0 _

variable {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable (ℬ : ℕ → τ) [GradedRing ℬ] (ρ : 𝒜 →+*ᵍ ℬ)
variable (ψ : R →+* B) (hψ : ∀ r, ψ r ∈ ℬ 0)

/-- Scalar restriction records the compatibility with the specified coefficient maps. -/
theorem actualTruncationIntRestriction_scalar (d₀ : ℕ) (r : R)
    (h : ρ (φ r) = ψ r) :
    actualTruncationIntRestriction 𝒜 ℬ ρ d₀ 0 (actualTruncationIntScalar 𝒜 φ hφ d₀ r) =
      actualTruncationIntScalar ℬ ψ hψ d₀ r := Subtype.ext h

end Scalars

section TensorSectionScalars

variable {X : RingedSpace.{u}} (L : X.Modules) [isInvertibleObject L]
variable {R : Type u} [CommRing R] (φ : R →+* globalSectionsRing X)

/-- The chosen base-ring map followed by the canonical global-function map of the section ring. -/
noncomputable def sectionScalarMapWith : R →+* ring L :=
  (algebraMap (globalSectionsRing X) (ring L)).comp φ

theorem sectionScalarMapWith_mem (r : R) : sectionScalarMapWith L φ r ∈ grading L 0 := by
  refine ⟨scalar L (φ r), ?_⟩
  exact (algebraMap_apply L (φ r)).symm

/-- The specified scalars in the actual lower-truncated tensor-power section algebra. -/
noncomputable def truncatedSectionScalarMapWith (d₀ : ℕ) :
    R →+* actualTruncationIntAlgebra (grading L) d₀ :=
  actualTruncationIntScalarMap (grading L) (sectionScalarMapWith L φ)
    (sectionScalarMapWith_mem L φ) d₀

@[simp] theorem truncatedSectionScalarMapWith_inclusion (d₀ : ℕ) (r : R) :
    actualTruncationIntInclusion (grading L) d₀ (truncatedSectionScalarMapWith L φ d₀ r) =
      DirectSum.of (degree L) 0 (scalar L (φ r)) := by
  rw [truncatedSectionScalarMapWith, actualTruncationIntInclusion_scalar]
  exact algebraMap_apply L (φ r)

end TensorSectionScalars

theorem actualTruncationDegree_cutoff_two_three_mem :
    (3 : ℕ) = 3 ∧ actualTruncationIndex 2 3 := ⟨rfl, ActualTruncation.index_three_mem⟩

/-! ### The concrete `ℚ[t²,t³]` truncation

For the standard grading on `ℚ[t]`, the condition that the coefficient of `t` vanish is
exactly the direct-sum lower truncation at `2`: it keeps the constant, quadratic and cubic
pieces (and every higher piece).  The carrier below is an explicit subring, so this model does
not silently replace the truncation by a Veronese subring.
-/

open Polynomial

theorem polynomial_coeff_one_mul_of_coeff_one_zero
    {p q : Polynomial ℚ} (hp : p.coeff 1 = 0) (hq : q.coeff 1 = 0) :
    (p * q).coeff 1 = 0 := by
  simp [Polynomial.mul_coeff_one, hp, hq]

def qPolyTruncation2 : Subring (Polynomial ℚ) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by change (0 : Polynomial ℚ).coeff 1 = 0; simp
  one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; norm_num [coeff_one]
  add_mem' := by
    intro p q hp hq
    change (p + q).coeff 1 = 0
    rw [coeff_add, hp, hq, add_zero]
  neg_mem' := by
    intro p hp
    change (-p).coeff 1 = 0
    rw [coeff_neg, hp, neg_zero]
  mul_mem' := by
    intro p q hp hq
    exact polynomial_coeff_one_mul_of_coeff_one_zero hp hq

theorem qPolyTruncation2_mem_iff (p : Polynomial ℚ) :
    p ∈ qPolyTruncation2 ↔ p.coeff 1 = 0 := Iff.rfl

theorem qPolyTruncation2_t_sq_mem : (Polynomial.X ^ 2 : Polynomial ℚ) ∈ qPolyTruncation2 := by
  simp [qPolyTruncation2]

theorem qPolyTruncation2_t_cube_mem : (Polynomial.X ^ 3 : Polynomial ℚ) ∈ qPolyTruncation2 := by
  simp [qPolyTruncation2]

theorem qPolyTruncation2_eq_adjoin_t_sq_t_cube :
    qPolyTruncation2 = Subring.closure ((Set.range (Polynomial.C : ℚ → Polynomial ℚ)) ∪
      {Polynomial.X ^ 2, Polynomial.X ^ 3}) := by
  let S := Subring.closure ((Set.range (Polynomial.C : ℚ → Polynomial ℚ)) ∪
    {Polynomial.X ^ 2, Polynomial.X ^ 3})
  have hC (a : ℚ) : C a ∈ S := Subring.subset_closure (Or.inl ⟨a, rfl⟩)
  have h2 : (X ^ 2 : Polynomial ℚ) ∈ S := Subring.subset_closure (Or.inr (by simp))
  have h3 : (X ^ 3 : Polynomial ℚ) ∈ S := Subring.subset_closure (Or.inr (by simp))
  have hpow : ∀ n : ℕ, 2 ≤ n → (X ^ n : Polynomial ℚ) ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn2 : n = 2
      · simpa [hn2] using h2
      by_cases hn3 : n = 3
      · simpa [hn3] using h3
      have hlt : n - 2 < n := by omega
      have hge : 2 ≤ n - 2 := by omega
      have heq : n = 2 + (n - 2) := by omega
      rw [heq, pow_add]
      exact S.mul_mem h2 (ih (n - 2) hlt hge)
  apply le_antisymm
  · intro p hp
    change p.coeff 1 = 0 at hp
    rw [← Polynomial.sum_monomial_eq p, Polynomial.sum_def]
    apply S.sum_mem
    intro n hn
    by_cases h0 : n = 0
    · subst n
      simpa using hC (p.coeff 0)
    by_cases h1 : n = 1
    · subst n
      simp [hp]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact S.mul_mem (hC _) (hpow n (by omega))
  · apply Subring.closure_le.mpr
    intro p hp
    rcases hp with ⟨a, rfl⟩ | hp
    · simp [qPolyTruncation2]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact qPolyTruncation2_t_sq_mem
      · exact qPolyTruncation2_t_cube_mem

end AlgebraicGeometry.RingedSpace.GradedSections
