module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ExactSequence
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion.Integral
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle

/-!
# Total Chern classes on vector-bundle K-theory

Total Chern classes are packaged as central units in the completed nonnegative
Chow ring and descended through the short-exact relations defining vector-bundle `K₀`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

/-- The completed total Chern-class value of a finite locally free module. -/
def totalChernValue (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ChowCohomology.Nonnegative.Completion δ p :=
  fun i ↦ classes.component E.obj i

/-- A coefficient of the completed total Chern-class value is the corresponding
Chern-class component. -/
theorem totalChernValue_apply (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) (i : ℕ) :
    totalChernValue δ p classes E i = classes.component E.obj i := rfl

/-- The constant coefficient of a total Chern-class value is one. -/
theorem totalChernValue_zero (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    totalChernValue δ p classes E 0 = ChowCohomology.one δ p := by
  exact classes.component_zero (Over.mk p) E.obj E.property

private theorem homogeneous_castDegree {i j : ℕ} (h : i = j)
    (x : ChowCohomology.Nonnegative.degree δ p i) :
    ChernClass.homogeneous δ p j
        (ChowCohomology.Nonnegative.Completion.castDegree δ p h x) =
      ChernClass.homogeneous δ p i x := by
  subst j
  rfl

/-- Every total Chern-class value is central in the completed Chow ring. -/
theorem totalChernValue_mem_center (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    totalChernValue δ p classes E ∈
      Set.center (ChowCohomology.Nonnegative.Completion δ p) := by
  apply Semigroup.mem_center_iff.mpr
  intro b
  apply ChowCohomology.Nonnegative.Completion.ext δ p
  intro n
  change ChowCohomology.Nonnegative.Completion.mul δ p b
      (totalChernValue δ p classes E) n =
    ChowCohomology.Nonnegative.Completion.mul δ p
      (totalChernValue δ p classes E) b n
  rw [ChowCohomology.Nonnegative.Completion.mul_apply,
    ChowCohomology.Nonnegative.Completion.mul_apply]
  let e : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} ≃
      {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} :=
    { toFun := fun ij ↦ ⟨ij.1.swap, by
          exact Finset.mem_antidiagonal.mpr (by
            simpa [Nat.add_comm] using Finset.mem_antidiagonal.mp ij.2)⟩
      invFun := fun ij ↦ ⟨ij.1.swap, by
          exact Finset.mem_antidiagonal.mpr (by
            simpa [Nat.add_comm] using Finset.mem_antidiagonal.mp ij.2)⟩
      left_inv := by intro ij; apply Subtype.ext; simp
      right_inv := by intro ij; apply Subtype.ext; simp }
  apply Finset.sum_equiv e (by simp)
  intro ij hij
  let hsum : ij.1.1 + ij.1.2 = n := Finset.mem_antidiagonal.mp ij.2
  let hsum' : ij.1.2 + ij.1.1 = n := by simpa [Nat.add_comm] using hsum
  change ChowCohomology.Nonnegative.Completion.antidiagonalMul δ p b
      (totalChernValue δ p classes E) n ij =
    ChowCohomology.Nonnegative.Completion.antidiagonalMul δ p
      (totalChernValue δ p classes E) b n (e ij)
  dsimp only [ChowCohomology.Nonnegative.Completion.antidiagonalMul,
    totalChernValue]
  dsimp [e]
  apply DirectSum.of_injective (ι := ℕ) n
  have hfinal :
      ChernClass.homogeneous δ p n
          (ChowCohomology.Nonnegative.Completion.castDegree δ p hsum
            (ChowCohomology.Nonnegative.mul δ p
              (b ij.1.1) (classes.component E.obj ij.1.2))) =
        ChernClass.homogeneous δ p n
          (ChowCohomology.Nonnegative.Completion.castDegree δ p hsum'
            (ChowCohomology.Nonnegative.mul δ p
              (classes.component E.obj ij.1.2) (b ij.1.1))) := by
    have hmul :
        ChernClass.homogeneous δ p (ij.1.1 + ij.1.2)
            (ChowCohomology.Nonnegative.mul δ p
              (b ij.1.1) (classes.component E.obj ij.1.2)) =
          ChernClass.homogeneous δ p (ij.1.2 + ij.1.1)
            (ChowCohomology.Nonnegative.mul δ p
              (classes.component E.obj ij.1.2) (b ij.1.1)) := by
      calc
        ChernClass.homogeneous δ p (ij.1.1 + ij.1.2)
            (ChowCohomology.Nonnegative.mul δ p
              (b ij.1.1) (classes.component E.obj ij.1.2)) =
          ChernClass.homogeneous δ p ij.1.1
            (b ij.1.1) * ChernClass.homogeneous δ p ij.1.2
              (classes.component E.obj ij.1.2) :=
            (DirectSum.of_mul_of _ _).symm
        _ = ChernClass.homogeneous δ p ij.1.2
            (classes.component E.obj ij.1.2) *
              ChernClass.homogeneous δ p ij.1.1 (b ij.1.1) :=
            ((classes.component_mem_center (Over.mk p) E.obj ij.1.2).comm _).symm
        _ = ChernClass.homogeneous δ p (ij.1.2 + ij.1.1)
            (ChowCohomology.Nonnegative.mul δ p
              (classes.component E.obj ij.1.2) (b ij.1.1)) :=
            DirectSum.of_mul_of _ _
    calc
      ChernClass.homogeneous δ p n
          (ChowCohomology.Nonnegative.Completion.castDegree δ p hsum
            (ChowCohomology.Nonnegative.mul δ p
              (b ij.1.1) (classes.component E.obj ij.1.2))) =
        ChernClass.homogeneous δ p (ij.1.1 + ij.1.2)
          (ChowCohomology.Nonnegative.mul δ p
            (b ij.1.1) (classes.component E.obj ij.1.2)) :=
        homogeneous_castDegree δ p hsum _
      _ = ChernClass.homogeneous δ p (ij.1.2 + ij.1.1)
          (ChowCohomology.Nonnegative.mul δ p
            (classes.component E.obj ij.1.2) (b ij.1.1)) := hmul
      _ = ChernClass.homogeneous δ p n
          (ChowCohomology.Nonnegative.Completion.castDegree δ p hsum'
            (ChowCohomology.Nonnegative.mul δ p
              (classes.component E.obj ij.1.2) (b ij.1.1))) :=
        (homogeneous_castDegree δ p hsum' _).symm
  simpa only [ChernClass.homogeneous] using hfinal

/-- Total Chern-class values satisfy the Whitney formula on short exact sequences. -/
theorem totalChernValue_shortExact (classes : ChernClass.Theory δ p)
    (C : ShortComplex X.Modules)
    [C.X₁.IsFiniteLocallyFree] [C.X₂.IsFiniteLocallyFree] [C.X₃.IsFiniteLocallyFree]
    (hC : C.ShortExact) :
    (fun i ↦ classes.component C.X₂ i) =
      ChowCohomology.Nonnegative.Completion.mul δ p
        (fun i ↦ classes.component C.X₁ i) (fun i ↦ classes.component C.X₃ i) := sorry

/-- Package a total Chern-class value as a unit of the center of the completed Chow ring. -/
def totalChernUnitValue (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (Submonoid.center (ChowCohomology.Nonnegative.Completion δ p))ˣ :=
  ChowCohomology.Nonnegative.Completion.unitOf δ p (totalChernValue δ p classes E)
    (totalChernValue_zero δ p classes E) (totalChernValue_mem_center δ p classes E)

/-- The underlying completed class of `totalChernUnitValue` is `totalChernValue`. -/
theorem totalChernUnitValue_val (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (totalChernUnitValue δ p classes E).val.val = totalChernValue δ p classes E := by
  exact ChowCohomology.Nonnegative.Completion.unitOf_val δ p _ _ _

/-- Short-exact relations lie in the kernel of the free additive lift of the
central-unit-valued total Chern class. -/
theorem relations_le_ker_totalChernClass (classes : ChernClass.Theory δ p) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ≤
      (FreeAbelianGroup.lift (fun E : ObjectProperty.FullSubcategory
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ↦
        Additive.ofMul (totalChernUnitValue δ p classes E))).ker := sorry

/-- The total Chern class as an additive homomorphism into the additive form of
the commutative group of central units. -/
def totalChernClassHom (classes : ChernClass.Theory δ p) :
    VectorBundleK0 X →+
      Additive ((Submonoid.center (ChowCohomology.Nonnegative.Completion δ p))ˣ) :=
  ObjectProperty.GrothendieckGroup.lift
    (fun E ↦ Additive.ofMul (totalChernUnitValue δ p classes E))
    (relations_le_ker_totalChernClass δ p classes)

/-- The bundled total Chern-class map takes a generator to its packaged total class. -/
theorem totalChernClassHom_of (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    totalChernClassHom δ p classes
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      Additive.ofMul (totalChernUnitValue δ p classes E) := by
  exact ObjectProperty.GrothendieckGroup.lift_of _ _ _

/-- The product-valued total Chern-class map obtained by forgetting the central-unit packaging. -/
def totalChernClass (classes : ChernClass.Theory δ p) (a : VectorBundleK0 X) :
    ChowCohomology.Nonnegative.Completion δ p :=
  (totalChernClassHom δ p classes a).toMul.val.val

/-- A vector-bundle generator maps to its completed total Chern-class value. -/
theorem totalChernClass_of (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    totalChernClass δ p classes
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      totalChernValue δ p classes E := by
  rw [totalChernClass, totalChernClassHom_of]
  rfl

/-- On a vector-bundle generator, every coefficient of the total Chern class is
the corresponding Chern-class component. -/
theorem totalChernClass_apply_of (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) (i : ℕ) :
    totalChernClass δ p classes
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) i =
      classes.component E.obj i := by
  rw [totalChernClass_of, totalChernValue_apply]

/-- The zero class maps to the convolution unit. -/
theorem totalChernClass_zero (classes : ChernClass.Theory δ p) :
    totalChernClass δ p classes 0 = 1 := by
  change (totalChernClassHom δ p classes 0).toMul.val.val = 1
  rw [map_zero]
  rfl

/-- Addition in vector-bundle `K₀` becomes convolution multiplication of total Chern classes. -/
theorem totalChernClass_add (classes : ChernClass.Theory δ p) (a b : VectorBundleK0 X) :
    totalChernClass δ p classes (a + b) =
      totalChernClass δ p classes a * totalChernClass δ p classes b := by
  change (totalChernClassHom δ p classes (a + b)).toMul.val.val = _
  rw [map_add]
  rfl

/-- Negation in vector-bundle `K₀` becomes formal inversion of total Chern classes. -/
theorem totalChernClass_neg (classes : ChernClass.Theory δ p) (a : VectorBundleK0 X) :
    totalChernClass δ p classes (-a) =
      ChowCohomology.Nonnegative.Completion.formalInverse δ p
        (totalChernClass δ p classes a) := sorry

/-- A negative vector-bundle generator maps to the formal inverse of its total Chern class. -/
theorem totalChernClass_neg_of (classes : ChernClass.Theory δ p)
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    totalChernClass δ p classes
        (-ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      ChowCohomology.Nonnegative.Completion.formalInverse δ p
        (totalChernValue δ p classes E) := by
  change (totalChernClassHom δ p classes
      (-ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E)).toMul.val.val = _
  rw [map_neg, totalChernClassHom_of]
  change (totalChernUnitValue δ p classes E).inv.val = _
  exact ChowCohomology.Nonnegative.Completion.unitOf_inv δ p
    (totalChernValue δ p classes E)
    (totalChernValue_zero δ p classes E)
    (totalChernValue_mem_center δ p classes E)

end AlgebraicGeometry.Scheme.VectorBundleK0
