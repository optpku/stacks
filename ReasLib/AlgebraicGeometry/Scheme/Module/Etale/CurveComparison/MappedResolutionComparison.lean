module

public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AcyclicAugmentedComparison

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe vC uC vD uD

namespace ActualMappedResolution
variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable [Abelian C] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {M : C} (I : InjectiveResolution M) (J : InjectiveResolution (F.obj M))

/-- Apply the actual exact coefficient functor to the source resolution. -/
abbrev complex : CochainComplex D ℕ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- Exactness at degree zero uses only exactness of F, not preservation of injectives. -/
theorem exactZero :
    (ShortComplex.mk (F.map (I.ι.f 0)) ((complex F I).d 0 1) (by
      change F.map (I.ι.f 0) ≫ F.map (I.cocomplex.d 0 1) = 0
      rw [← F.map_comp, I.ι_f_zero_comp_complex_d, F.map_zero])).Exact := by
  exact I.exact₀.map F

/-- Exactness of the mapped resolution in positive degrees. -/
theorem exactSucc (n : ℕ) :
    (ShortComplex.mk ((complex F I).d n (n + 1)) ((complex F I).d (n + 1) (n + 2))
      ((complex F I).d_comp_d n (n + 1) (n + 2))).Exact := by
  exact (I.exact_succ n).map F

/-- The zeroth comparison extends the target augmentation along the mapped source augmentation. -/
instance mappedAugmentation_mono : Mono (F.map (I.ι.f 0)) := by infer_instance

/-- The actual injective extension of the target augmentation along the mapped monomorphism. -/
def zero : (complex F I).X 0 ⟶ J.cocomplex.X 0 :=
  @Injective.factorThru _ _ _ _ _ _ (J.ι.f 0) (F.map (I.ι.f 0)) (mappedAugmentation_mono F I)

set_option backward.isDefEq.respectTransparency false in
/-- The first comparison component is the exactness/injectivity descent of the zeroth differential. -/
def one : (complex F I).X 1 ⟶ J.cocomplex.X 1 :=
  (exactZero F I).descToInjective (zero F I J ≫ J.cocomplex.d 0 1)
    (by
      dsimp [zero]
      rw [← Category.assoc, Injective.comp_factorThru, J.ι_f_zero_comp_complex_d])

/-- The constructed first two components commute with the first differential. -/
theorem zero_one_comm : (complex F I).d 0 1 ≫ one F I J = zero F I J ≫ J.cocomplex.d 0 1 := by
  apply (exactZero F I).comp_descToInjective

/-- Each successive component is the actual descent supplied by exactness and target injectivity. -/
def succ (n : ℕ) (g : (complex F I).X n ⟶ J.cocomplex.X n)
    (g' : (complex F I).X (n + 1) ⟶ J.cocomplex.X (n + 1))
    (w : (complex F I).d n (n + 1) ≫ g' = g ≫ J.cocomplex.d n (n + 1)) :
    Σ' g'' : (complex F I).X (n + 2) ⟶ J.cocomplex.X (n + 2),
      (complex F I).d (n + 1) (n + 2) ≫ g'' = g' ≫ J.cocomplex.d (n + 1) (n + 2) :=
  ⟨(exactSucc F I n).descToInjective (g' ≫ J.cocomplex.d (n + 1) (n + 2))
    (by
      change (complex F I).d n (n + 1) ≫ (g' ≫ J.cocomplex.d (n + 1) (n + 2)) = 0
      rw [← Category.assoc, w, Category.assoc, HomologicalComplex.d_comp_d, comp_zero]),
    (exactSucc F I n).comp_descToInjective _ _⟩

/-- The full cochain comparison is built recursively from the specified injective lifts. -/
def map : complex F I ⟶ J.cocomplex :=
  CochainComplex.mkHom _ _ (zero F I J) (one F I J) (zero_one_comm F I J).symm
    (fun n ⟨g, g', w⟩ ↦ ⟨(succ F I J n g g' w.symm).1, (succ F I J n g g' w.symm).2.symm⟩)

/-- The mapped-resolution comparison is the augmented comparison for its exact
image complex, with the same recursive injective lifts. -/
theorem map_eq_augmented :
    map F I J =
      ActualAcyclicAugmented.map (hmono := mappedAugmentation_mono F I)
        (complex F I) (F.map (I.ι.f 0)) (by
        change F.map (I.ι.f 0) ≫ F.map (I.cocomplex.d 0 1) = 0
        rw [← F.map_comp, I.ι_f_zero_comp_complex_d, F.map_zero])
        (exactZero F I) (exactSucc F I) J := rfl

/-- The actual comparison extends the identity map of the coefficient object. -/
theorem map_augmentation : F.map (I.ι.f 0) ≫ (map F I J).f 0 = J.ι.f 0 := by
  change F.map (I.ι.f 0) ≫ zero F I J = J.ι.f 0
  exact Injective.comp_factorThru _ _

end ActualMappedResolution
