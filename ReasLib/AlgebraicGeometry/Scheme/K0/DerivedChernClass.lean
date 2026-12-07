module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernClass
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Definedness
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated
import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Commutation
public import ReasLib.CategoryTheory.Pretriangulated.K0.Universal

/-!
# Total Chern classes on perfect `K₀`

When a scheme or each of its irreducible components is quasi-compact, derived
total Chern classes descend through triangle relations to a multiplicative map
`K0 X → Completion δ p`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)

/-- For `X` locally of finite type over a universally catenary scheme `S` with
dimension function `δ`, quasi-compactness of `X`, or of every irreducible component
of `X`, makes Chern classes of every perfect complex defined. -/
theorem isDefined_of_hqc
    (δ : S → ℤ) (p : X ⟶ S)
    [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    ChernClass.Derived.IsDefined E.obj := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  rcases hqc with hX | hComponents
  · letI : CompactSpace X := hX
    exact ChernClass.Derived.isDefined_of_compactSpace E.obj E.property
  · exact ChernClass.Derived.isDefined_of_compactComponents E.obj E.property hComponents

variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

/-- The completed total Chern-class value of a perfect complex. -/
def totalChernValue
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    ChowCohomology.Nonnegative.Completion δ p :=
  ChernClass.Derived.totalClass δ p classes E.obj E.property (isDefined_of_hqc δ p hqc E)

/-- A coefficient of the completed total Chern-class value is the corresponding
derived Chern-class component. -/
theorem totalChernValue_apply
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) (i : ℕ) :
    totalChernValue δ p hqc classes E i =
      ChernClass.Derived.totalClass δ p classes E.obj E.property
        (isDefined_of_hqc δ p hqc E) i := rfl

/-- The constant coefficient of a total Chern-class value is one. -/
theorem totalChernValue_zero
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    totalChernValue δ p hqc classes E 0 = ChowCohomology.one δ p := sorry

private theorem fullHomogeneous_cast {i j : ℤ} (h : i = j)
    (x : ChowCohomology.degree δ p i) :
    DirectSum.of (ChowCohomology.degree δ p) j (h ▸ x) =
      DirectSum.of (ChowCohomology.degree δ p) i x := by
  subst j
  rfl

private theorem fullHomogeneous_castDegree {i j : ℕ} (h : i = j)
    (x : ChowCohomology.Nonnegative.degree δ p i) :
    DirectSum.of (ChowCohomology.degree δ p) (j : ℤ)
        (ChowCohomology.Nonnegative.Completion.castDegree δ p h x) =
      DirectSum.of (ChowCohomology.degree δ p) (i : ℤ) x := by
  subst j
  rfl

private theorem fullHomogeneous_mul {i j : ℕ}
    (x : ChowCohomology.Nonnegative.degree δ p i)
    (y : ChowCohomology.Nonnegative.degree δ p j) :
    DirectSum.of (ChowCohomology.degree δ p) ((i + j : ℕ) : ℤ)
        (ChowCohomology.Nonnegative.mul δ p x y) =
      DirectSum.of (ChowCohomology.degree δ p) (i : ℤ) x *
        DirectSum.of (ChowCohomology.degree δ p) (j : ℤ) y := by
  rw [DirectSum.of_mul_of]
  exact fullHomogeneous_cast δ p (ChowCohomology.Nonnegative.degree_add i j) _

/-- Every total Chern-class value is central in the completed Chow ring. -/
theorem totalChernValue_mem_center
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    totalChernValue δ p hqc classes E ∈
      Set.center (ChowCohomology.Nonnegative.Completion δ p) := by
  classical
  apply Semigroup.mem_center_iff.mpr
  intro b
  apply ChowCohomology.Nonnegative.Completion.ext δ p
  intro n
  change ChowCohomology.Nonnegative.Completion.mul δ p b
      (totalChernValue δ p hqc classes E) n =
    ChowCohomology.Nonnegative.Completion.mul δ p
      (totalChernValue δ p hqc classes E) b n
  rw [ChowCohomology.Nonnegative.Completion.mul_apply,
    ChowCohomology.Nonnegative.Completion.mul_apply]
  let e : {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} ≃
      {ij : ℕ × ℕ // ij ∈ Finset.antidiagonal n} :=
    { toFun := fun ij ↦ ⟨ij.1.swap, Finset.mem_antidiagonal.mpr (by
        simpa [Nat.add_comm] using Finset.mem_antidiagonal.mp ij.2)⟩
      invFun := fun ij ↦ ⟨ij.1.swap, Finset.mem_antidiagonal.mpr (by
        simpa [Nat.add_comm] using Finset.mem_antidiagonal.mp ij.2)⟩
      left_inv := by intro ij; apply Subtype.ext; rfl
      right_inv := by intro ij; apply Subtype.ext; rfl }
  apply Finset.sum_equiv e (by simp)
  intro ij _
  apply DirectSum.of_injective (ι := ℤ) (n : ℤ)
  change DirectSum.of (ChowCohomology.degree δ p) (n : ℤ)
      (ChowCohomology.Nonnegative.Completion.antidiagonalMul δ p b
        (totalChernValue δ p hqc classes E) n ij) =
    DirectSum.of (ChowCohomology.degree δ p) (n : ℤ)
      (ChowCohomology.Nonnegative.Completion.antidiagonalMul δ p
        (totalChernValue δ p hqc classes E) b n (e ij))
  dsimp only [ChowCohomology.Nonnegative.Completion.antidiagonalMul]
  rw [fullHomogeneous_castDegree, fullHomogeneous_castDegree,
    fullHomogeneous_mul, fullHomogeneous_mul]
  exact ((ChernClass.Derived.component_mem_center δ p classes E.obj E.property
    (isDefined_of_hqc δ p hqc E) ij.1.2).comm _).symm

/-- Package a total Chern-class value as a unit of the center of the completed Chow ring. -/
def totalChernUnitValue
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    (Submonoid.center (ChowCohomology.Nonnegative.Completion δ p))ˣ :=
  ChowCohomology.Nonnegative.Completion.unitOf δ p
    (totalChernValue δ p hqc classes E)
    (totalChernValue_zero δ p hqc classes E)
    (totalChernValue_mem_center δ p hqc classes E)

/-- The underlying completed class of `totalChernUnitValue` is `totalChernValue`. -/
theorem totalChernUnitValue_val
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    (totalChernUnitValue δ p hqc classes E).val.val =
      totalChernValue δ p hqc classes E := by
  exact ChowCohomology.Nonnegative.Completion.unitOf_val δ p _ _ _

/-- Distinguished-triangle relations lie in the kernel of the free additive lift of the
central-unit-valued total Chern class. -/
theorem relations_le_ker_totalChernClass
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) :
    TriangulatedK0.relations (RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) ≤
      (FreeAbelianGroup.lift fun E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace) ↦
        Additive.ofMul (totalChernUnitValue δ p hqc classes E)).ker := by
  rw [TriangulatedK0.relations, AddSubgroup.closure_le]
  rintro _ ⟨⟨T, hT⟩, rfl⟩
  have hqc' : (∀ Z : irreducibleComponents X, IsCompact (Z : Set X)) ∨
      CompactSpace X := hqc.symm
  have hWhitney := ChernClass.Derived.totalClass_distinguished δ p classes
    (RingedSpace.ModuleDerived.Perfect.ι.mapTriangle.obj T)
    (RingedSpace.ModuleDerived.Perfect.ι.map_distinguished T hT)
    T.obj₁.property T.obj₂.property T.obj₃.property (Or.inr (Or.inr hqc'))
  have hUnits : totalChernUnitValue δ p hqc classes T.obj₂ =
      totalChernUnitValue δ p hqc classes T.obj₁ *
        totalChernUnitValue δ p hqc classes T.obj₃ := by
    apply Units.ext
    apply Subtype.ext
    exact hWhitney
  change (FreeAbelianGroup.lift fun E :
    RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace) ↦
      Additive.ofMul (totalChernUnitValue δ p hqc classes E))
        (TriangulatedK0.relation _ T) = 0
  simp only [TriangulatedK0.relation, map_sub, FreeAbelianGroup.lift_apply_of]
  have hAdd : Additive.ofMul (totalChernUnitValue δ p hqc classes T.obj₂) =
      Additive.ofMul (totalChernUnitValue δ p hqc classes T.obj₁) +
        Additive.ofMul (totalChernUnitValue δ p hqc classes T.obj₃) := hUnits
  rw [hAdd, add_sub_cancel_left, sub_self]

/-- The total Chern class as an additive homomorphism into the additive form of
the commutative group of central units. -/
def totalChernClassHom
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) :
    K0 X →+
      Additive ((Submonoid.center (ChowCohomology.Nonnegative.Completion δ p))ˣ) :=
  TriangulatedK0.lift
    (fun E ↦ Additive.ofMul (totalChernUnitValue δ p hqc classes E))
    (relations_le_ker_totalChernClass δ p hqc classes)

/-- The bundled total Chern-class map takes a generator to its packaged total class. -/
theorem totalChernClassHom_of
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    totalChernClassHom δ p hqc classes (TriangulatedK0.of E) =
      Additive.ofMul (totalChernUnitValue δ p hqc classes E) := by
  exact TriangulatedK0.lift_of _ _ _

/-- The product-valued total Chern-class map obtained by forgetting the central-unit packaging. -/
def totalChernClass
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) (a : K0 X) :
    ChowCohomology.Nonnegative.Completion δ p :=
  (totalChernClassHom δ p hqc classes a).toMul.val.val

/-- A perfect-complex generator maps to its completed total Chern-class value. -/
theorem totalChernClass_of
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p)
    (E : RingedSpace.ModuleDerived.Perfect (X := X.toRingedSpace)) :
    totalChernClass δ p hqc classes (TriangulatedK0.of E) =
      totalChernValue δ p hqc classes E := by
  rw [totalChernClass, totalChernClassHom_of]
  rfl

/-- The zero class maps to the convolution unit. -/
theorem totalChernClass_zero
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) :
    totalChernClass δ p hqc classes 0 = 1 := by
  change (totalChernClassHom δ p hqc classes 0).toMul.val.val = 1
  rw [map_zero]
  rfl

/-- Addition in perfect `K₀` becomes convolution multiplication of total Chern classes. -/
theorem totalChernClass_add
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) (a b : K0 X) :
    totalChernClass δ p hqc classes (a + b) =
      totalChernClass δ p hqc classes a * totalChernClass δ p hqc classes b := by
  change (totalChernClassHom δ p hqc classes (a + b)).toMul.val.val = _
  rw [map_add]
  rfl

/-- The total Chern class of a finite locally free module, placed in degree zero, recovers
the vector-bundle total Chern class. -/
theorem totalChernClass_comp_toK0
    (hqc : CompactSpace X ∨ ∀ C : irreducibleComponents X, IsCompact (C : Set X))
    (classes : ChernClass.Theory δ p) (a : VectorBundleK0 X) :
    totalChernClass δ p hqc classes (VectorBundleK0.toK0 X a) =
      VectorBundleK0.totalChernClass δ p classes a := sorry

end AlgebraicGeometry.Scheme.K0
